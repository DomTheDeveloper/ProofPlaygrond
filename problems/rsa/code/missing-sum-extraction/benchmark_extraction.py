"""Measured comparison of the uploaded sieve and streaming repository screens.

Generate labels outside each solver, run methods in fresh processes, and retain
per-input observations. Source uploads remain unmodified.
"""
from __future__ import annotations
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import resource
import statistics
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ATLAS=HERE.parent/'atlas-maps'
ROOT=HERE.parents[3]
sys.path.insert(0,str(ATLAS))
from sum_extraction import StreamingIndex, balanced_sum_interval, extract_sum, crt_extract


def original_functions(path):
    # Read the original source but omit its top-level print/benchmark loop.
    # Every solver definition and global constant is the upload's exact AST.
    source=Path(path).read_text()
    tree=ast.parse(source,filename=str(path))
    kept=[node for node in tree.body if isinstance(node,(ast.Import,ast.ImportFrom,ast.FunctionDef,ast.Assign))]
    ns={}
    exec(compile(ast.Module(body=kept,type_ignores=[]),str(path),'exec'),ns)
    return ns


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def synthetic():
    from sympy import nextprime
    rng=random.Random(20261130073)
    rows=[]
    for bits in (24,32,40,48,56,64):
        for geometry,trials in (('balanced',12),('close',6)):
            for trial in range(trials):
                while True:
                    q=int(nextprime(rng.randrange(1<<(bits//2-1),1<<(bits//2))))
                    if geometry=='close':
                        p=int(nextprime(q))
                    else:
                        p=int(nextprime(rng.randrange(q+1,2*q)))
                    n=p*q
                    if q<p<2*q and n.bit_length()==bits:
                        break
                rows.append(dict(id=f'fresh-{bits}-{geometry}-{trial}',N=str(n),p=str(p),q=str(q),
                                 actual_bits=bits,geometry=geometry,source='fresh',trial=trial))
    return rows


def worker(args):
    rows=json.loads(Path(args.dataset).read_text())
    method=args.worker
    shared=None
    old=None
    if method=='streaming':
        shared=StreamingIndex()
    elif method in ('original','fermat','uploaded_mitm'):
        old=original_functions(Path(args.original_dir)/('mitm2.py' if method=='uploaded_mitm' else 'extract.py'))
    start_all=time.perf_counter_ns()
    outputs=[]
    for row in rows:
        n=int(row['N'])
        low,high=balanced_sum_interval(n)
        start=time.perf_counter_ns()
        if method=='streaming':
            out=extract_sum(n,low,high,shared=shared,max_blocks=4096,max_squares=100000)
            result_pair=out['pair']
        elif method=='original':
            width,survivors,tests,pair=old['sieve_strategy'](n,[p for p in old['ODD_PRIMES'] if p<=97])
            out=dict(status='factor' if pair else 'exhausted',pair=pair,width=width,
                     survivors=survivors,square_tests=tests,total_ns=time.perf_counter_ns()-start)
            result_pair=pair
        elif method=='fermat':
            tests,pair=old['baseline_fermat'](n)
            out=dict(status='factor' if pair else 'exhausted',pair=pair,square_tests=tests,
                     total_ns=time.perf_counter_ns()-start)
            result_pair=pair
        elif method=='uploaded_mitm':
            pair,peak=old['mitm'](n,old['FILT'])
            out=dict(status='factor' if pair else 'exhausted',pair=pair,peak_table=peak,
                     total_ns=time.perf_counter_ns()-start)
            result_pair=pair
        elif method in ('crt_join','crt_scan','crt_join_early','crt_scan_early'):
            out=crt_extract(n,low,high,mode='join' if method.startswith('crt_join') else 'scan',
                            max_outputs=None,stop_on_factor=method.endswith('_early'))
            result_pair=out['pair']
        else:
            raise ValueError(method)
        out['outer_ns']=time.perf_counter_ns()-start
        out['id']=row['id']
        out['geometry']=row['geometry']
        out['source']=row['source']
        out['actual_bits']=n.bit_length()
        out['interval_width']=high-low+1
        out['verified']=bool(result_pair and tuple(sorted(map(int,result_pair)))==tuple(sorted((int(row['p']),int(row['q'])))))
        assert not result_pair or out['verified'],(method,row,out)
        outputs.append(out)
    report=dict(method=method,build_ns=shared.build_ns if shared else 0,
                diagnostics_ns=shared.diagnostics_ns if shared else 0,
                index_serialized_bytes=shared.serialized_bytes if shared else None,
                index_python_graph_bytes=shared.python_graph_bytes if shared else None,
                total_queries_ns=time.perf_counter_ns()-start_all,
                measured_query_sum_ns=sum(r['outer_ns'] for r in outputs),
                peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                rows=outputs)
    Path(args.output).write_text(json.dumps(report,indent=2)+'\n')


def main(args):
    out=Path(args.output)
    out.mkdir(parents=True,exist_ok=True)
    corpus=json.loads(Path(args.corpus).read_text())
    dataset=[]
    for group in ('extract.py','cov.py','mitm2.py'):
        for i,row in enumerate(corpus[group]):
            row=dict(row)
            row.update(id=f'{group}-{i}',source=group)
            dataset.append(row)
    fresh=synthetic()
    dataset+=fresh
    (out/'inputs.json').write_text(json.dumps(dataset,indent=2)+'\n')
    upload=[r for r in dataset if r['source']=='extract.py']
    crts=[r for r in dataset if r['source']=='mitm2.py']
    (out/'upload-extract-inputs.json').write_text(json.dumps(upload,indent=2)+'\n')
    (out/'upload-mitm-inputs.json').write_text(json.dumps(crts,indent=2)+'\n')
    runs=[]
    for method,inputs in (('original','upload-extract-inputs.json'),('fermat','upload-extract-inputs.json'),
                          ('streaming','inputs.json'),('crt_scan','upload-mitm-inputs.json'),
                          ('crt_join','upload-mitm-inputs.json'),('uploaded_mitm','upload-mitm-inputs.json'),
                          ('crt_join_early','upload-mitm-inputs.json'),('crt_scan_early','upload-mitm-inputs.json')):
        for rep in range(3):
            dest=out/f'{method}-{rep}.json'
            command=[sys.executable,str(Path(__file__).resolve()),'--worker',method,'--dataset',str(out/inputs),
                     '--original-dir',args.original_dir,'--output',str(dest)]
            subprocess.run(command,check=True)
            r=json.loads(dest.read_text())
            print(method,rep,'queries',len(r['rows']),'verified',sum(x['verified'] for x in r['rows']),
                  'query_seconds',r['measured_query_sum_ns']/1e9,'RSS_KiB',r['peak_rss_kib'],flush=True)
            runs.append(dict(method=method,rep=rep,path=dest.name))
    report=dict(python=sys.version,platform=platform.platform(),cpu_count=os.cpu_count(),
                cpu_model=next((line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')),None),
                seed=20261130073,counts={s:sum(r['source']==s for r in dataset) for s in sorted({r['source'] for r in dataset})},
                benchmark_source_sha256=sha(__file__),extractor_source_sha256=sha(ATLAS/'sum_extraction.py'),
                upload_source_sha256=sha(Path(args.original_dir)/'extract.py'),
                input_sha256=sha(out/'inputs.json'),runs=runs,
                timing_scope='Per-input measured wall time includes public setup, screening and verification. Streaming reusable index build and serialization/size diagnostics are separate. Workers are fresh sequential processes; RSS is whole-worker Linux high-water, including interpreter/imports/output records. Three repeats on a shared virtual host, not a scaling forecast.',
                factor_label_policy='p and q enter generation and after-return comparison only; solver inputs are N, public interval, budgets and shared index.')
    (out/'benchmark-metadata.json').write_text(json.dumps(report,indent=2)+'\n')
    originals=[json.loads((out/f'original-{i}.json').read_text()) for i in range(3)]
    streams=[json.loads((out/f'streaming-{i}.json').read_text()) for i in range(3)]
    fermats=[json.loads((out/f'fermat-{i}.json').read_text()) for i in range(3)]
    cmp=[]
    for row in upload:
        get=lambda runs: statistics.median(next(x['outer_ns'] for x in run['rows'] if x['id']==row['id']) for run in runs)
        o,s,f=get(originals),get(streams),get(fermats)
        so=next(x for x in streams[0]['rows'] if x['id']==row['id'])
        cmp.append(dict(id=row['id'],bits=row['actual_bits'],geometry=row['geometry'],
                        original_median_ns=o,streaming_median_ns=s,fermat_median_ns=f,
                        original_over_streaming=o/s,streaming_over_fermat=s/f,
                        streaming_blocks=so['blocks'],streaming_square_tests=so['square_tests']))
    summary=dict(upload_comparison=cmp,streaming_all_verified=all(x['verified'] for x in streams[0]['rows']),
                 streaming_median_build_ns=statistics.median(x['build_ns'] for x in streams),
                 streaming_index_serialized_bytes=streams[0]['index_serialized_bytes'],
                 streaming_index_python_graph_bytes=streams[0]['index_python_graph_bytes'],
                 original_median_rss_kib=statistics.median(x['peak_rss_kib'] for x in originals),
                 streaming_median_rss_kib=statistics.median(x['peak_rss_kib'] for x in streams))
    (out/'benchmark-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--original-dir',required=True)
    p.add_argument('--corpus')
    p.add_argument('--output',required=True)
    p.add_argument('--worker')
    p.add_argument('--dataset')
    args=p.parse_args()
    worker(args) if args.worker else main(args)

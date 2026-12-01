"""Frozen optional local-lift ablation, with N-specific row setup charged."""
from pathlib import Path
import json
import random
import hashlib
import sys
import time
import resource
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'atlas-maps'))
from sum_extraction import StreamingIndex,extract_sum,balanced_sum_interval
from sympy import nextprime

OUT=Path(__file__).resolve().parents[2]/'artifacts'/'missing-sum-extraction'/'improvements'

def main():
    OUT.mkdir(parents=True,exist_ok=True)
    rng=random.Random(202611300731)
    inputs=[]
    for bits in (64,72,80):
        for trial in range(24):
            while True:
                q=int(nextprime(rng.randrange(1<<(bits//2-1),1<<(bits//2))))
                p=int(nextprime(rng.randrange(q+1,2*q)))
                n=p*q
                if q<p<2*q and n.bit_length()==bits:
                    break
            inputs.append(dict(bits=bits,trial=trial,N=str(n),p=str(p),q=str(q)))
    configs=[('base',{}),('dyadic10',dict(dyadic_bits=10)),
             ('dyadic10-triadic5',dict(dyadic_bits=10,triadic_power=5))]
    rows=[]
    builds=[]
    for name,params in configs:
        shared=StreamingIndex(**params)
        builds.append(dict(name=name,params=params,build_ns=shared.build_ns,
                           index_serialized_bytes=shared.serialized_bytes,
                           index_python_graph_bytes=shared.python_graph_bytes))
        for row in inputs:
            n=int(row['N']);low,high=balanced_sum_interval(n)
            answer=extract_sum(n,low,high,shared=shared,max_blocks=4096,max_squares=100000)
            answer.update(config=name,trial=row['trial'],actual_bits=row['bits'])
            if answer['pair']:
                assert tuple(sorted(answer['pair']))==tuple(sorted((int(row['p']),int(row['q']))))
            rows.append(answer)
    summary=[]
    for name,_ in configs:
        for bits in (64,72,80):
            data=[r for r in rows if r['config']==name and r['actual_bits']==bits]
            summary.append(dict(config=name,bits=bits,trials=len(data),factored=sum(r['status']=='factor' for r in data),
                                elapsed_ms=sum(r['total_ns'] for r in data)/1e6,
                                setup_ms=sum(r['setup_ns'] for r in data)/1e6,
                                blocks=sum(r['blocks'] for r in data),
                                projected_positions=sum(r['projected_positions'] for r in data),
                                squares=sum(r['square_tests'] for r in data)))
    result=dict(seed=202611300731,budgets=dict(max_blocks=4096,max_squares=100000),
                inputs=inputs,builds=builds,summary=summary,rows=rows,
                source_sha256=hashlib.sha256((Path(__file__).resolve().parents[1]/'atlas-maps'/'sum_extraction.py').read_bytes()).hexdigest(),
                peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                scope='One sequential ablation pass, fixed public ratio interval, exact bit sizes. Build costs separate; extra lift row creation is charged in setup. Labels used after return. Timing differences need replication before broad claims.')
    (OUT/'lift-ablation.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(builds=builds,summary=summary),indent=2))

if __name__=='__main__':main()

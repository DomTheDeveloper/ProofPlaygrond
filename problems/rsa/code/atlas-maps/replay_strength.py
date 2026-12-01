#!/usr/bin/env python3
"""Replay a frozen solver-strength fixture with labels confined to the scorer.

Example:
  python3 problems/rsa/code/atlas-maps/replay_strength.py \
    --solver-dir problems/rsa/code/atlas-maps \
    --cases problems/rsa/artifacts/solver-strength/cases-primary.json \
    --output /tmp/solver-strength-primary.json --configs default compact

Input is a JSON object containing a `cases` array. Results are accepted only after
checking a proper divisor and exact multiplication. Solver imports, fixture
generation, process creation, and outer label comparisons are excluded from the
per-call solve timer and disclosed separately. Each call runs in a fresh process.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
import math
import multiprocessing as mp
import os
from pathlib import Path
import platform
import resource
import statistics
import sys
import time


def exact_pair(n, pair):
    try:
        if pair is None or len(pair) != 2:
            return None
        q,p = sorted(map(int,pair))
        return (q,p) if 1<q<=p<n and q*p == n else None
    except (ValueError,TypeError):
        return None


def worker(conn, solver_dir, n, config):
    started=time.perf_counter()
    try:
        sys.path.insert(0,solver_dir)
        import geniustree
        imported=time.perf_counter()
        kwargs={}
        if config == 'compact':
            kwargs['include_catalog']=False
        elif config == 'public_balanced_bounds':
            kwargs['tooth_bounds']=(max(2,math.isqrt(n//2)),math.isqrt(2*n))
        elif config != 'default':
            raise ValueError(f'unknown config {config}')
        start=time.perf_counter()
        ans=geniustree.solve(n,**kwargs)
        elapsed=time.perf_counter()-start
        found=[]
        for d in ans.get('proper_small_divisors_through_199',()):
            pair=exact_pair(n,(d,n//d))
            if pair:
                found.append(('small_divisor',pair))
        for name,keys in [('minus3',('factor_pair',)),('tooth_search',('pair',)),
                          ('factorization',('pair','factor_pair','factors'))]:
            for key in keys:
                pair=exact_pair(n,ans.get(name,{}).get(key))
                if pair:
                    found.append((name,pair))
        for key in ('pair','factor_pair','factors'):
            pair=exact_pair(n,ans.get(key))
            if pair:
                found.append(('top_level',pair))
        out=dict(status='completed',elapsed_seconds=elapsed,import_seconds=imported-started,
                 verified_pairs=[[str(q),str(p)] for q,p in sorted({pair for _,pair in found})],
                 factor_methods=sorted({name for name,_ in found}),
                 factorization=ans.get('factorization'),
                 minus3_status=ans.get('minus3',{}).get('status'),
                 minus3_search=ans.get('minus3',{}).get('search'),
                 tooth_search=ans.get('tooth_search'),
                 catalog_rows=len(ans.get('A_catalog',())),
                 max_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024,
                 kwargs=kwargs)
    except BaseException as e:
        out=dict(status='error',error=f'{type(e).__name__}: {e}',elapsed_seconds=time.perf_counter()-started,
                 verified_pairs=[],factor_methods=[])
    conn.send(out)
    conn.close()


def summarize(records):
    groups=defaultdict(list)
    for row in records:
        groups[(row['family'],row['nominal_bits'],row['config'])].append(row)
    result=[]
    for (family,bits,config),rows in groups.items():
        times=[r['elapsed_seconds'] for r in rows if r['status']=='completed']
        result.append(dict(family=family,nominal_bits=bits,config=config,total=len(rows),
                           factors=sum(bool(r.get('verified_pairs')) for r in rows),
                           status_counts=dict(Counter(r['status'] for r in rows)),
                           median_seconds=statistics.median(times) if times else None,
                           max_seconds=max(times) if times else None,
                           factor_methods=dict(Counter((r.get('factorization') or {}).get('method','legacy')
                                                       for r in rows if r.get('verified_pairs')))))
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver-dir',type=Path,required=True)
    parser.add_argument('--cases',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--configs',nargs='+',default=['default'])
    parser.add_argument('--timeout',type=float,default=5.0)
    args=parser.parse_args()
    src=args.solver_dir.resolve()
    data=json.loads(args.cases.read_text())
    cpu=next((line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
              if line.startswith('model name')),platform.processor())
    result=dict(fixture_sha256=hashlib.sha256(args.cases.read_bytes()).hexdigest(),
                source_sha256={str(p.relative_to(src)):hashlib.sha256(p.read_bytes()).hexdigest()
                               for p in sorted(src.rglob('*.py'))},
                configs=args.configs,timeout_seconds=args.timeout,
                hardware=dict(cpu=cpu,python=sys.version,platform=platform.platform(),affinity=sorted(os.sched_getaffinity(0))),
                timing='Fresh process per solve. perf_counter around solve only; includes lazy index builds. Imports and whole-process wall separately recorded. Shared host, no CPU exclusivity.',
                method='Solver receives N and explicit public configuration only. p/q fixture labels are read only by the outer scorer.',
                cases=data['cases'],records=[])
    ctx=mp.get_context('fork')
    all_start=time.perf_counter()
    for i,case in enumerate(data['cases']):
        n=int(case['N'])
        for config in args.configs:
            recv,send=ctx.Pipe(duplex=False)
            process=ctx.Process(target=worker,args=(send,str(src),n,config))
            wall=time.perf_counter();process.start();send.close()
            if recv.poll(args.timeout):
                try:
                    out=recv.recv()
                except EOFError:
                    out=dict(status='crash',exitcode=process.exitcode,verified_pairs=[],factor_methods=[])
                process.join(1)
            else:
                out=dict(status='timeout',elapsed_seconds=args.timeout,verified_pairs=[],factor_methods=[])
            if process.is_alive():
                process.terminate();process.join()
            recv.close()
            out.update(id=case['id'],family=case['family'],nominal_bits=case['nominal_bits'],
                       actual_bits=n.bit_length(),config=config,process_wall_seconds=time.perf_counter()-wall)
            if 'p' in case:
                expected=sorted((case['p'],case['q']),key=int)
                out['recovered_expected_pair']=expected in out.get('verified_pairs',[])
                if out.get('verified_pairs') and not out['recovered_expected_pair']:
                    raise AssertionError(f'wrong pair on {case["id"]}')
            result['records'].append(out)
        args.output.write_text(json.dumps(result,indent=2)+'\n')
        if (i+1)%32==0 or case['family'] not in ('balanced','balanced_cross_bit','unbalanced'):
            print(f'{i+1}/{len(data["cases"])} {case["id"]}',flush=True)
    result['wall_seconds']=time.perf_counter()-all_start
    result['summary']=summarize(result['records'])
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result['summary'],indent=2))


if __name__=='__main__':
    main()

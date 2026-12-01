#!/usr/bin/env python3
"""Reproduce fresh public multiplier windows beyond the archived center searches.

Stops at the first independently verified target factor. All exclusion records
concern their own k*N half-sum interval. No factor labels enter the search API.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import platform
import sys
from time import perf_counter
from zipfile import ZipFile

from multiplier_search import ATLAS, StreamingIndex, search_multipliers


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--challenges',type=Path,required=True)
    parser.add_argument('--historical-audit',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--seconds',type=float,default=120.0)
    args=parser.parse_args()
    args.output.parent.mkdir(parents=True,exist_ok=True)
    started=perf_counter()
    archive=json.loads(args.challenges.read_text())
    targets={}
    for row in archive['queries']:
        targets.setdefault(row['N'],row['label'])
    paths=(Path(__file__),Path(__file__).with_name('multiplier_search.py'),
           ATLAS/'sum_extraction.py',ATLAS/'progression_fibers.py',
           ATLAS/'power_fiber_search.py',ATLAS/'power_congruences.py')
    with ZipFile(args.historical_audit) as z:
        inspected={name:z.read(name).decode() for name in
                   ('run_weighted.py','weighted.cpp','results/weighted-280.txt',
                    'results/weighted-2048.txt')}
    shared=StreamingIndex(width=16384,dyadic_bits=10,triadic_power=5)
    record={
        'environment':{'python':sys.version,'platform':platform.platform()},
        'source_hashes':{str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
        'input_sha256':hashlib.sha256(args.challenges.read_bytes()).hexdigest(),
        'historical_archive_sha256':hashlib.sha256(args.historical_audit.read_bytes()).hexdigest(),
        'historical_overlap_audit':{
            'inspected_sources':inspected,
            'interpretation':'For odd k,N, prior k=1..262144 and8192 consecutive sum positions cover exactly first4096 half-sum positions. Prior measured Python campaign extends odd k<=63 through half-sum offset2^20−1. This campaign starts at2^20 and excludes k=1. Other archived transformed searches can overlap subsets; no claim of globally disjoint original-N coverage.',
            'prior_half_sum_offsets':[0,(1<<20)-1],
        },
        'policy':{'multipliers':list(range(3,64,2)), 'half_sum_offset':1<<20,
                  'rsa_280_half_sum_steps':1<<30,'other_half_sum_steps':1<<26,
                  'max_blocks_per_target':1<<24,'max_blocks_per_multiplier':1<<20,
                  'max_squares_per_target':1_000_000,'driver_seconds_target':args.seconds,
                  'deadline_scope':'checked between targets; per-target calls have finite work caps'},
        'index':{'width':shared.width,'dyadic_bits':shared.dyadic_bits,
                 'triadic_power':shared.triadic_power,'build_ns':shared.build_ns,
                 'diagnostics_ns':shared.diagnostics_ns,
                 'serialized_bytes':shared.serialized_bytes,
                 'python_graph_bytes':shared.python_graph_bytes},
        'queries':[],'stopped_on_factor':False,
    }
    def save():
        queries=record['queries']
        windows=[w for q in queries for w in q['windows']]
        record['elapsed_seconds']=perf_counter()-started
        record['summary']={
            'targets':len(queries),'factors':sum(q['status']=='factor' for q in queries),
            'complete_windows':sum(w['complete'] for w in windows),
            'attempted_windows':len(windows),
            'all_targets_complete':len(queries)==len(targets) and all(q['all_windows_complete'] for q in queries),
            'blocks':sum(q['blocks'] for q in queries),
            'square_tests':sum(q['square_tests'] for q in queries),
            'query_seconds':sum(q['total_ns'] for q in queries)/1e9,
            'scope':'Counts of weighted half-sum positions are not counts of distinct original p+q candidates.',
        }
        args.output.write_text(json.dumps(record,indent=2)+'\n')
    for decimal,label in targets.items():
        if perf_counter()-started>=args.seconds:
            record['driver_deadline_reached']=True
            break
        steps=(1<<30) if label=='RSA-280' else (1<<26)
        out=search_multipliers(int(decimal),multipliers=tuple(range(3,64,2)),
                              half_sum_offset=1<<20,half_sum_steps=steps,
                              max_blocks=1<<24,blocks_per_multiplier=1<<20,
                              max_squares=1_000_000,shared=shared)
        out['label']=label
        record['queries'].append(out)
        print(json.dumps({'target':label,'status':out['status'],'blocks':out['blocks'],
                          'squares':out['square_tests'],'seconds':out['total_ns']/1e9}),flush=True)
        if out['status']=='factor':
            p,q=out['pair']
            assert 1<p<=q and p*q==int(decimal)
            record['stopped_on_factor']=True
            save()
            print('STOP: VERIFIED TARGET FACTOR',label,p,q,flush=True)
            return
        save()
    save()
    print(json.dumps(record['summary'],indent=2),flush=True)


if __name__=='__main__':
    main()

#!/usr/bin/env python3
"""Run stored challenge integers through the actual solver; stop on first factor."""
from __future__ import annotations

import argparse
from dataclasses import asdict
from datetime import datetime, timezone
from hashlib import sha256
import json
from math import gcd
import os
from pathlib import Path
import platform
import resource
import sys
from time import perf_counter, perf_counter_ns

HERE = Path(__file__).resolve().parent
RSA = HERE.parents[1]
DEFAULT_TARGETS = RSA / 'challenges.txt'
DEFAULT_OUTPUT = RSA / 'artifacts/challenge-solver/attempts.json'


def load_targets(path):
    targets = []
    names, integers = set(), set()
    for number, raw in enumerate(Path(path).read_text().splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith('#'):
            continue
        label, separator, decimal = line.partition(':')
        label, decimal = label.strip(), decimal.strip()
        if not separator or not label or not decimal.isascii() or not decimal.isdecimal():
            raise ValueError(f'invalid challenge line {number}')
        n = int(decimal)
        if n < 2 or label in names or n in integers:
            raise ValueError(f'invalid or duplicate challenge line {number}')
        names.add(label); integers.add(n)
        targets.append({'label':label, 'N':str(n), 'bits':n.bit_length()})
    return sorted(targets, key=lambda t:(t['bits'], t['label']))


def source_hashes():
    paths = [HERE/name for name in ('factor_solver.py','conventional_factors.py',
                                    'run_challenges.py','residues.py')]
    paths += [HERE.parent/'residue-lifts'/name for name in ('engine.py','rounded_hints.py')]
    return {str(p.relative_to(RSA)):sha256(p.read_bytes()).hexdigest() for p in paths}


def hardware():
    model = None
    info = Path('/proc/cpuinfo')
    if info.exists():
        model = next((line.split(':',1)[1].strip() for line in info.read_text().splitlines()
                      if line.startswith('model name')), None)
    return {'python':sys.version, 'platform':platform.platform(), 'processor':model,
            'affinity':sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else None,
            'timing_scope':'Single process; shared caches persist across inputs; shared host, one measured pass.'}


def verify(n, result):
    if result.get('status') != 'factored':
        return None
    pair = result.get('factors')
    if not isinstance(pair,(tuple,list)) or len(pair)!=2:
        raise AssertionError('factor result has no two-factor witness')
    p,q = pair
    if (type(p) is not int or type(q) is not int or not 1 < q <= p < n
            or p*q != n or n % p or n % q):
        raise AssertionError('invalid proper-factor witness')
    return p,q


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--targets', type=Path, default=DEFAULT_TARGETS)
    parser.add_argument('--output', type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument('--labels', nargs='+', help='exact labels; default all stored challenge targets')
    parser.add_argument('--budget', type=json.loads, help='JSON SolverBudget field overrides')
    parser.add_argument('--seconds-per-target', type=float, default=None,
                        help='optional cooperative per-target deadline; finite operation caps always apply')
    parser.add_argument('--cpu', type=int, help='optional permitted CPU affinity')
    parser.add_argument('--resume-sums', type=Path,
                        help='continue each target at its recorded next_sum; disable other search stages')
    args=parser.parse_args()
    if args.seconds_per_target is not None and args.seconds_per_target < 0:
        parser.error('--seconds-per-target must be nonnegative')
    if args.cpu is not None:
        if not hasattr(os,'sched_getaffinity') or args.cpu not in os.sched_getaffinity(0):
            parser.error('requested CPU is not in the permitted affinity')
        os.sched_setaffinity(0,{args.cpu})
    beginning=perf_counter_ns()
    from factor_solver import SolverBudget, solve_factor
    import_ns=perf_counter_ns()-beginning
    targets=load_targets(args.targets)
    if args.labels:
        wanted=set(args.labels)
        absent=wanted-{t['label'] for t in targets}
        if absent:parser.error('unknown labels: '+', '.join(sorted(absent)))
        targets=[t for t in targets if t['label'] in wanted]
    changes=args.budget or {}
    continuations={}
    if args.resume_sums:
        previous=json.loads(args.resume_sums.read_text())
        for row in previous['results']:
            result=row['result']
            next_s=result.get('next_sum',result.get('coverage',{}).get('next_sum'))
            if next_s is not None:
                continuations[row['label']]=(row['N'],int(next_s))
        changes={**changes,'trial_limit':0,'pm1_bound':0,'rho_steps':0,
                 'multiplier_count':0,'multiplier_steps':0}
    budget=SolverBudget(**changes)
    before=source_hashes()
    report={'generated_utc':datetime.now(timezone.utc).isoformat(), 'status':'running',
            'input_file':str(args.targets.resolve()), 'input_sha256':sha256(args.targets.read_bytes()).hexdigest(),
            'source_sha256':before, 'environment':hardware(), 'budget':asdict(budget),
            'seconds_per_target':args.seconds_per_target, 'module_import_ns':import_ns,
            'scope':'Actual N-only recovery attempts; supplied hints and archived factor labels are not used. Stop on the first verified proper factor.',
            'target_count':len(targets), 'results':[],
            'resume_source':str(args.resume_sums) if args.resume_sums else None}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    def save():
        report['whole_process_elapsed_ns']=perf_counter_ns()-beginning
        report['peak_process_rss_bytes']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*1024
        temporary=args.output.with_suffix(args.output.suffix+'.tmp')
        temporary.write_text(json.dumps(report,indent=2)+'\n')
        temporary.replace(args.output)
    def found(label,n,pair,method):
        p,q=pair
        report.update(status='factored',success={'label':label,'N':str(n),'p':str(p),'q':str(q),'method':method})
        save()
        print('FACTOR_FOUND '+json.dumps(report['success']),flush=True)
    # Detect cross-target common factors before individual searches.
    tick=perf_counter_ns();count=0
    for i,target in enumerate(targets):
        n=int(target['N'])
        for other in targets[:i]:
            d=gcd(n,int(other['N']));count+=1
            if 1<d<n:
                pair=tuple(sorted((d,n//d),reverse=True))
                verify(n,{'status':'factored','factors':pair})
                found(target['label'],n,pair,'pairwise_challenge_gcd')
                return 0
    report['batch_gcd']={'pairs_tested':count,'elapsed_ns':perf_counter_ns()-tick,'proper_factors':0}
    save()
    for i,target in enumerate(targets):
        n=int(target['N']);next_s=None
        if args.resume_sums:
            if target['label'] not in continuations:
                raise ValueError('no safe continuation for '+target['label'])
            old_n,next_s=continuations[target['label']]
            if int(old_n)!=n:raise ValueError('continuation input mismatch')
        tick=perf_counter_ns()
        deadline=None if args.seconds_per_target is None else perf_counter()+args.seconds_per_target
        result=solve_factor(n,budget=budget,next_sum=next_s,deadline=deadline,measure=True)
        elapsed=perf_counter_ns()-tick
        v=perf_counter_ns();pair=verify(n,result);outer_verify=perf_counter_ns()-v
        row={**target,'wall_ns':elapsed,'outer_verification_ns':outer_verify,'result':result}
        report['results'].append(row)
        if pair:
            found(target['label'],n,pair,result.get('method'))
            return 0
        save()
        print(json.dumps({'target':target['label'],'bits':target['bits'],'status':result['status'],
                          'reason':result.get('reason'),'seconds':round(elapsed/1e9,6),
                          'completed':i+1,'of':len(targets)}),flush=True)
    after=source_hashes()
    report['source_unchanged_during_run']=before==after
    if before!=after:
        report['status']='source_changed_during_run';save()
        raise RuntimeError('source changed during the run; retain this record and rerun the final edition')
    report['status']='no_factor_within_declared_work';save()
    print('RUN_COMPLETE '+json.dumps({'targets':len(targets),'seconds':report['whole_process_elapsed_ns']/1e9,
                                     'output':str(args.output)}),flush=True)
    return 0


if __name__=='__main__':
    raise SystemExit(main())

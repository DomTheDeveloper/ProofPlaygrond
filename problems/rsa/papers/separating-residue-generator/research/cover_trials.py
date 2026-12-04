"""Replay fresh-process complete timings, exhaustive checks and bounded frozen controls."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
import platform
from random import Random
import resource
import subprocess
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
ORIGINAL_72 = (55991841533, 56582143537)
SEED = 0xF4C72026
MODES = ('baseline', 'primitive')

def is_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))

def fixture(bits, case):
    rng = Random(SEED + 257*bits + case)
    def draw():
        while True:
            x = rng.getrandbits(bits//2-1) | (1 << (bits//2-1)) | 1
            if is_prime(x):
                return x
    while True:
        p, q = sorted((draw(), draw()))
        if p != q and (p*q).bit_length() == bits:
            return p, q

def verify(n, result, known=None):
    if result['status'] == 'prime':
        assert known is None and is_prime(n)
        return
    p, q = sorted((result['factor'], result['cofactor']))
    if not (1 < p <= q < n and p*q == n and gcd(n, result['residue']) == result['factor']):
        raise AssertionError((n, result))
    if known is not None and (p, q) != known:
        raise AssertionError(('wrong labeled factor', n, result))

def one_run(n, mode):
    from generator_preprocess import generate
    if mode=='wheel':
        from single_class_wheel import generate_wheel
    if mode=='farey':
        from farey_generator import generate_farey
    start = perf_counter()
    if mode=='farey':
        result=generate_farey(n)
    elif mode=='wheel':
        result=generate_wheel(n)
    elif mode=='balanced_first':
        result=generate(n, balanced_first=True)
    elif mode=='primitive':
        result=generate(n, primitive=True)
    else:
        result=generate(n)
    elapsed = perf_counter() - start
    return dict(mode=mode, seconds=round(elapsed, 6),
                peak_rss_kib_linux=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                result=result)

def worker(args, mode, n):
    cmd = [sys.executable, str(Path(__file__).resolve()), 'worker', '--mode', mode,
           '--input', str(n), '--baseline-dir', str(args.baseline_dir),
           '--primitive-dir', str(args.primitive_dir), '--support-dir', str(args.support_dir), '--wheel-dir', str(args.wheel_dir), '--farey-dir', str(args.farey_dir)]
    return json.loads(subprocess.check_output(cmd, text=True))

def matched(args, suite):
    if suite in ('public72','additional72','farey72'):
        inputs = [(72, None, ORIGINAL_72, 3)]
    elif suite in ('fresh64','additional64','farey64'):
        inputs = [(64, i, fixture(64,i), 1) for i in range(4)]
    elif suite in ('fresh76','feasible76','farey76'):
        inputs = [(76, 0, fixture(76,0), 1)]
    else:
        raise ValueError(suite)
    modes=('farey',) if suite=='farey76' else ('baseline','farey') if suite.startswith('farey') else ('balanced_first','wheel') if suite.startswith('additional') else ('primitive','balanced_first','wheel') if suite=='feasible76' else MODES
    rows = []
    for bits, case, factors, repeats in inputs:
        assert all(is_prime(x) for x in factors)
        n = factors[0]*factors[1]
        for turn in range(repeats):
            order = modes if (turn+(case or 0))%2 == 0 else modes[::-1]
            for mode in order:
                try:
                    row = worker(args, mode, n)
                except subprocess.CalledProcessError as error:
                    if error.returncode >= 0:
                        raise
                    rows.append(dict(mode=mode, n=n, bits=bits, p=factors[0], q=factors[1],
                                     case=case, repeat=turn, status="process_terminated",
                                     signal=-error.returncode))
                    print(suite, bits, case, turn, mode, "terminated", -error.returncode,file=sys.stderr,flush=True)
                    continue
                verify(n, row['result'], factors)
                row.update(n=n, bits=bits, p=factors[0], q=factors[1], case=case, repeat=turn)
                rows.append(row)
                print(suite, bits, case, turn, mode, row['seconds'], row['peak_rss_kib_linux'],file=sys.stderr,flush=True)
    return dict(suite=suite,seed_rule='Fresh balanced products: 0xF4C72026 + 257*bits + case',
                timings='Fresh process per call. Timer surrounds only generate(N) after driver import. Labels checked afterwards in parent. Linux peak RSS includes interpreter.',
                rows=rows)

def exhaustive():
    from generator_preprocess import generate
    from collision_generator import harvey_window
    counts, stages = Counter(), Counter()
    for n in range(2,20001):
        result=generate(n, primitive=True)
        expected = 'prime' if is_prime(n) else 'factor'
        assert result['status'] == expected
        verify(n, result)
        counts[expected] += 1
        stages[result['stage']] += 1
    primes = [i for i in range(3,400,2) if is_prime(i)]
    eligible = 0
    statuses = {mode:Counter() for mode in MODES}
    for p in primes:
        for q in primes:
            if p >= q or p*p*8 < p*q:
                continue
            eligible += 1
            for mode in MODES:
                opts = {'primitive': True} if mode=='primitive' else {}
                result = harvey_window(p*q,8,4,base=2,**opts)
                if result['status']=='order_too_small':
                    statuses[mode]['order_too_small'] += 1
                else:
                    verify(p*q,result,(p,q))
                    statuses[mode][result['method']] += 1
    return dict(complete_integer_range=[2,20000],classification=counts,stages=stages,
                pairs_below_400=eligible, direct_r8_m4_base2=statuses)

def bounded(args):
    from collision_generator import harvey_window
    from generator_trials import check_nocollision
    path = args.support_dir/'orbit_controls.json'
    contents = path.read_bytes()
    rows = []
    for item in json.loads(contents):
        n = int(item['N'],0)
        if n.bit_length()>8192:
            continue
        answers = {}
        for mode in MODES:
            opts = {'primitive':True} if mode=='primitive' else {}
            start=perf_counter()
            run=harvey_window(n,16,32,base=2,j_cap=2,**opts)
            elapsed=perf_counter()-start
            if run['status']=='factor':
                verify(n,run,tuple(sorted(int(v,0) for v in item['labels'])))
            elif run['status']!='no_factor' or run['full_window']:
                raise AssertionError((n,run))
            answers[mode] = dict(seconds=round(elapsed,6),result=run)
        p,q=map(lambda v:int(v,0),item['labels'])
        checked=check_nocollision(n,p,q)
        assert not checked['global_matches'] and not checked['proper_local_matches']
        rows.append(dict(bits=n.bit_length(),n_hex=hex(n),answers=answers,
                         independent_full_menu=checked))
    return dict(input_sha256=sha256(contents).hexdigest(),r=16,m=32,j_cap=2,base=2,
                labels='Nine frozen ordinary inputs through 8192 bits. The published full-window difference verifier checks the capped original marks containing the retained subset.',
                rows=rows)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('suite',choices=('worker','public72','fresh64','fresh76','feasible76','additional72','additional64','farey72','farey64','farey76','exhaustive','bounded'))
    parser.add_argument('--input',type=int)
    parser.add_argument('--mode',choices=MODES+('balanced_first','wheel','farey'),default='primitive')
    for name in ('primitive','baseline','support','wheel','farey'):
        parser.add_argument('--'+name+'-dir',type=Path,default=HERE)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    src = args.baseline_dir if args.suite=='worker' and args.mode=='baseline' else args.primitive_dir
    sys.path[:0]=[str(src.resolve()),str(args.support_dir.resolve()),str(args.wheel_dir.resolve()),str(args.farey_dir.resolve())]
    if args.suite=='worker':
        print(json.dumps(one_run(args.input,args.mode)))
        return
    if args.suite=='bounded':
        data=bounded(args)
    elif args.suite=='exhaustive':
        data=exhaustive()
    else:
        data=matched(args,args.suite)
    import flint
    data.update(python=platform.python_version(),python_flint=flint.__version__)
    answer=json.dumps(data,indent=2)+'\n'
    if args.output:
        args.output.write_text(answer)
    else:
        print(answer,end='')

if __name__=='__main__':
    main()

"""Rebuild or independently verify the published local tables and the sawtooth wheel."""
import argparse
import csv
import hashlib
import importlib.util
import io
import json
from itertools import combinations
from pathlib import Path
from random import Random
import subprocess
import sys
from time import perf_counter

from geniustree import MODULI, affine_accepts, affine_candidates, primes_through, solve
from residues import (ATLAS_PRIMES, SumWindowIndex, candidate_sums, local_charts,
                      packed_squares, sum_residues, sum_square_residues)

RSA = Path(__file__).resolve().parents[2]
ARTIFACTS = RSA / 'artifacts' / 'sum-residues'
WHEEL_PATH = Path('sawtooth-search/code/sawtooth_search.py')


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def fields(ell):
    sums = [set() for _ in range(ell)]
    gaps = [set() for _ in range(ell)]
    for u in range(ell):
        for v in range(ell):
            r = u*v % ell
            sums[r].add((u+v) % ell)
            gaps[r].add((u-v) % ell)
    return sums, gaps


def check_fields():
    out = io.StringIO(newline='')
    writer = csv.writer(out, lineterminator='\n')
    writer.writerow(('ell', 'N_mod_ell', 'sum_residues', 'gap_residues', 'sum_square_residues', 'half_sum_residues'))
    total = 0
    for ell in MODULI:
        sums, gaps = fields(ell)
        sq = {i*i % ell for i in range(ell)}
        for r in range(ell):
            expected = sums[r]
            projection = {s*s % ell for s in expected}
            require(tuple(sorted(expected)) == sum_residues(r, ell), ('sum', ell, r))
            require(tuple(sorted(gaps[r])) == sum_residues(-r, ell), ('gap', ell, r))
            require(set(sum_square_residues(r, ell)) == projection, ('normalized', ell, r))
            if r:
                chi = 1 if r in sq else -1
                neg_chi = 1 if -r % ell in sq else -1
                require(len(projection) * 4 == ell + chi + 1 + neg_chi, ('size', ell, r))
                require((len(projection) == 1) == (ell == 3 or ell == 5 and chi < 0), ('singleton', ell, r))
                if ell == 5 and chi < 0:
                    require(projection == {2*r % ell}, ('mod5', r))
                for h, k in ((1, 0), (-2, 3), (0, 1)):
                    affine = {(h*s+k*r) % ell for s in expected}
                    require(affine_candidates(r, ell, h, k) == affine, ('affine', ell, r, h))
                    if h:
                        observed = {v for v in range(ell) if affine_accepts(r, ell, h, k, v)}
                        require(observed == affine, ('membership', ell, r, h))
            if ell in ATLAS_PRIMES:
                chart = local_charts(r)[str(ell)]
                half = {s * ((ell+1)//2) % ell for s in expected}
                truth = [sorted(x) for x in (expected, gaps[r], projection, half)]
                require([chart[k] for k in ('sum_residues','gap_residues','sum_square_residues')] == truth[:3],
                        ('published', ell, r))
                writer.writerow([ell,r] + [' '.join(map(str, row)) for row in truth])
            total += 1
    for ell in ATLAS_PRIMES:
        for t in primes_through(199):
            chart = local_charts(ell*t)[str(ell)]
            if t == ell:
                require('exact_under_distinct_prime_promise' not in chart, ('square', ell))
                continue
            exact = chart['exact_under_distinct_prime_promise']
            require(exact == {'sum_residue': (t+ell)%ell, 'sum_square_residue': (t+ell)**2%ell,
                              'gap_residue': abs(t-ell)%ell}, ('base-ell digit', ell, t))
    flags = b''.join(packed_squares(ell) for ell in ATLAS_PRIMES)
    require(len(flags) == 13, 'packed flag length')
    return total, out.getvalue().encode(), flags


def check_windows():
    count = 0
    rng = Random(27011)
    for width in (1, 8, 19, 256, 257):
        idx = SumWindowIndex(width)
        for ell, inv2, rows in idx.tables:
            sq = {x*x % ell for x in range(ell)}
            for r, row in enumerate(rows):
                for start in range(ell):
                    phase = start*inv2 % ell
                    actual = (row >> phase) & ((1 << width)-1)
                    expected = sum(1 << j for j in range(width)
                                   if ((start+2*j)**2-4*r) % ell in sq)
                    require(actual == expected, ('phase', ell, r, start, width))
        for _ in range(60):
            n = rng.randrange(2, 1 << 43)
            lo = rng.randrange(-100, 1 << 42)
            hi = lo + rng.randrange(0, 700)
            sqs = [(m,{x*x % m for x in range(m)}) for m in ATLAS_PRIMES]
            ref = [s for s in range(lo,hi+1) if s % 2 == 1-n%2
                   and all((s*s-4*n) % m in squares for m,squares in sqs)]
            require(list(candidate_sums(n,lo,hi,idx)) == ref, ('window', n,lo,hi))
            count += 1
    return count


def check_wheel(current):
    m = current._SUM_MOD
    squares = [x*x % m for x in range(m)]
    qr = set(squares)
    for r in range(m):
        expected = bytearray((m+7)//8)
        for a, s in enumerate(squares):
            if (s-r) % m in qr:
                expected[a//8] |= 1 << (a%8)
        require(current._half_sum_wheel(r) == int.from_bytes(expected,'little'), ('whole wheel', r))
    return m*m


def check_promotion(mod):
    m = mod._SUM_MOD
    total = 0
    for mask in (1, 1 << (m - 1), 130, 0x01020408, mod._half_sum_wheel(77), mod._half_sum_wheel(1)):
        row = mod._WheelRow(mask)
        ordered = [i for i in range(m) if mask >> i & 1]
        for phase in (m - 1, 0, 1, *range(0,m,71), m - 1):
            offset = next((i for i,v in enumerate(ordered) if v >= phase),len(ordered))
            expected = [ordered[(offset+j) % len(ordered)] + m*((offset+j)//len(ordered)) for j in range(16)]
            require(list(row.offsets(phase)) == expected, ('wheel reuse', phase))
            total += 1
        require(row.ordered is not None, 'row must have been promoted')
    return total


def outcome(mod, n, prime_cuts, budget):
    trace = []
    try:
        pair = mod.getPairs(n, prime_cuts=prime_cuts, max_work=budget, trace=lambda x,h: trace.append((x,h)))
    except mod.SearchLimitExceeded:
        pair = 'budget'
    return pair, trace


def profile_hash(v):
    v.pop('sum_gap_residues',None)
    v.pop('sum_window',None)
    v.pop('power_sum_congruences',None)
    v.pop('tooth_search',None)
    # This regression compares the pre-existing diagnostic profile. New factor
    # results and runtime telemetry have their own exact-verifier/budget tests.
    for k in ('factorization','sum_search','status','factors','catalog_included','residue_recovery'):
        v.pop(k,None)
    for k in ('affine_sets','sum_gap_residues','sum_window','power_sum_congruences','tooth_search',
              'factorization','residue_recovery'):
        v['costs'].pop(k,None)
    return hashlib.sha256(json.dumps(v,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def regression(previous_rsa, current):
    prev = module(previous_rsa / WHEEL_PATH, 'previous_wheel')
    values = [2, 6, 35, 91, 211*227, 227*233, 101*4093, 2**90+33, 2**1020+51]
    command = ("from geniustree import solve;import sys,json;"
               "print(json.dumps([solve(int(n),sieve_index_limit=0,minus3_blocks=0) for n in sys.argv[1:]]))")
    raw = subprocess.check_output([sys.executable,'-c',command,*map(str,values)],
                                  cwd=previous_rsa/'code'/'atlas-maps')
    for n, old in zip(values,json.loads(raw),strict=True):
        new = solve(n,sieve_index_limit=0,minus3_blocks=0,sum_window=(430,446))
        require(profile_hash(new) == profile_hash(old), ('profile', n))
    cases = list(combinations(primes_through(199),2))
    for q,p in cases:
        for pc in (False,True):
            a = outcome(current,q*p,pc,None)
            require(a[0] == (p,q) and a == outcome(prev,q*p,pc,None), ('free trace',q,p,pc))
    rng = Random(116339)
    bounded = 0
    pool = list(primes_through(20000))[500:]
    for _ in range(55):
        q,p = sorted(rng.sample(pool,2))
        for pc in (False,True):
            for budget in (0,1,7,16,250,None):
                require(outcome(current,q*p,pc,budget) == outcome(prev,q*p,pc,budget), ('budget trace',q,p,pc,budget))
                bounded += 1
    return {'profiles':len(values),'small_trace_cases':2*len(cases),'budget_trace_cases':bounded}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write-tables',action='store_true')
    parser.add_argument('--previous-rsa',type=Path,help='optional previous checkout, point to problems/rsa')
    args = parser.parse_args()
    t = perf_counter()
    count, data, flags = check_fields()
    for name, payload in [('residues.csv',data),('quadratic-residues.bin',flags)]:
        path = ARTIFACTS / name
        if args.write_tables:
            path.write_bytes(payload)
        require(path.read_bytes() == payload, name)
    current = module(RSA / WHEEL_PATH, 'current_wheel')
    result = {'odd_primes':len(MODULI), 'product_residue_rows':count, 'published_rows':sum(ATLAS_PRIMES),
              'whole_wheel_cells':check_wheel(current), 'whole_windows':check_windows(),
              'repeated_wrap_checks':check_promotion(current),
              'quadratic_payload_bytes':len(flags),'csv_bytes':len(data)}
    if args.previous_rsa:
        result['regression'] = regression(args.previous_rsa.resolve(),current)
    result['elapsed_seconds'] = perf_counter() - t
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()

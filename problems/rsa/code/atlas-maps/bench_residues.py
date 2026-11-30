"""Reproduce costed comparisons on generated, distinct semiprimes (Python standard library)."""
from itertools import combinations
from math import floor, isqrt
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter_ns as clock
import gc
import json
import os
import platform
import resource
import struct
import tracemalloc

from geniustree import MODULI, primes_through
from residues import ATLAS_PRIMES, SumWindowIndex, _atlas_sums, square_table, sum_residues

WIDTH, BUDGET = 256, 8


def check(ok):
    if not ok:
        raise AssertionError("independent result check failed")


def sequence(pool, size, seed, exclude=()):
    rng, seen, out = Random(seed), set(exclude), []
    while len(out) < size:
        q,p = sorted(rng.sample(pool,2))
        n = q*p
        if n not in seen:
            seen.add(n)
            out.append((n,q,p))
    return out


def datasets():
    small = [p for p in primes_through(4093) if p >= 257]
    train = sequence(small,8192,2026113001)
    blocked = {n for n,_,_ in train}
    old_test = sequence(small,4096,2026113002,blocked)
    blocked.update(n for n,_,_ in old_test)
    large = [p for p in primes_through(2**20-1) if p >= 2**19]
    return (sequence(small,4096,2026113006,blocked), sequence(large,1024,2026113007),
            [(q*p,q,p) for q,p in combinations([v for v in small if v>=2048],2)])


def pair_rows(moduli, masks=False):
    table = []
    for m in moduli:
        buckets = [set() for _ in range(m)]
        for u in range(m):
            for v in range(m):
                buckets[u*v % m].add((u+v) % m)
        if masks:
            rows = tuple(sum(1 << s for s in b) for b in buckets)
        else:
            rows = tuple(tuple(sorted(b)) for b in buckets)
        table.append(rows)
    return tuple(table)


def row_build(name):
    if name == 'stored rows':
        return pair_rows(MODULI)
    if name == 'stored inverses':
        return tuple(tuple(pow(x,-1,m) for x in range(1,m)) for m in MODULI)
    if name == 'square flags':
        return tuple(square_table(m) for m in MODULI)
    return ()


def row_query(name, idx, rs):
    if name == 'stored rows':
        return tuple(rows[r] for rows,r in zip(idx,rs))
    if name == 'square flags':
        return tuple(sum_residues(r,m) for m,r in zip(MODULI,rs))
    if name == 'stored inverses':
        return tuple(tuple(sorted({(x+r*iv) % m for x,iv in enumerate(ivs,1)})) if r else tuple(range(m))
                     for m,r,ivs in zip(MODULI,rs,idx))
    return tuple(tuple(sorted({(x+r*pow(x,-1,m)) % m for x in range(1,m)})) if r else tuple(range(m))
                 for m,r in zip(MODULI,rs))


def bounds(n, low, high):
    q0 = max(low, (n+high-1)//high)
    s = isqrt(4*n)
    s += s*s < 4*n
    s += s%2
    stop = q0+n//q0
    return s, stop-stop%2


def scalar_sums(selected, first, count, reverse, built):
    js = reversed(range(count)) if reverse else range(count)
    for j in js:
        s = first+2*j
        if built:
            for m,mask in selected:
                if not ((mask >> (s % m)) & 1):
                    break
            else:
                yield s
        else:
            # Same predicate, no shared index: Euler's criterion includes zero.
            for m,r in selected:
                if pow((s*s-4*r)%m,(m-1)//2,m) == m-1:
                    break
            else:
                yield s


def packed_sums(idx, selected, first, count, reverse):
    bits = idx.block(selected,first,count)
    while bits:
        if reverse:
            j = bits.bit_length()-1
            bits ^= 1 << j
        else:
            bit = bits & -bits
            j = bit.bit_length()-1
            bits ^= bit
        yield first+2*j


def guard(name,idx,n,prepared):
    lo,hi,selected = prepared
    ends,tests = [lo,hi], 0
    count = min(WIDTH,(hi-lo)//2+1)
    for side in (0,1):
        first = hi-2*(count-1) if side else lo
        it = (packed_sums(idx,selected,first,count,bool(side)) if name == 'tiled windows' else
              scalar_sums(selected,first,count,bool(side),name == 'scalar masks'))
        accepted = 0
        for s in it:
            accepted += 1
            if accepted == 1:
                ends[side] = s
            tests += 1
            disc = s*s-4*n
            d = isqrt(disc)                     # L4: candidate supplied by local filters
            if d*d == disc and (s-d)%2 == 0:
                q,p = (s-d)//2,(s+d)//2         # L5: exact square, roots still require verification
                if 1 < q < p and q*p == n:
                    return (s,s,(q,p),tests)
            if accepted == BUDGET:
                break
    return (*ends,None,tests)


def direction(n,x,sl,sh):
    h = x*x+n
    if sl*x > h:
        return True
    if sh*x <= h:
        return False
    return None


def descend(n,low,high,result,teacher=None):
    a,b = isqrt(n)+1,min(high,n//low)
    sl,sh = result[:2]
    certified = steps = 0
    while a < b:
        x = (a+b)//2
        d = direction(n,x,sl,sh)
        steps += 1
        certified += d is not None
        if teacher is None:
            if d is None:
                return None,certified,steps
        else:
            check(d is None or d == (teacher>x))
            d = teacher>x
        if d:
            a = x+1
        else:
            b = x
    return a,certified,steps


def guard_build(name):
    if name == 'tiled windows':
        return SumWindowIndex(WIDTH)
    if name == 'scalar masks':
        return pair_rows(ATLAS_PRIMES,masks=True)
    return ()


def prepare_guard(name,idx,n,low,high):
    if name == 'tiled windows':
        selected = idx.prepare(n)
    elif name == 'scalar masks':
        selected = tuple((m,rows[n%m]) for m,rows in zip(ATLAS_PRIMES,idx))
    else:
        selected = tuple((m,n%m) for m in ATLAS_PRIMES)
    return (*bounds(n,low,high),selected)


def clear():
    square_table.cache_clear()
    _atlas_sums.cache_clear()
    gc.collect()


def measurements(name, build, setup, query, verify, data):
    clear()
    t = clock()
    idx = build(name)
    build_time = clock()-t if idx else 0
    phases = [0,0,0]
    first = None
    for row in data:
        t = clock()
        prep = setup(name,idx,row[0])
        a = clock()
        answer = query(name,idx,row[0],prep)
        b = clock()
        verify(row,answer,prep)
        c = clock()
        times = (a-t,b-a,c-b)
        if first is None:
            first = times
        for j,elapsed in enumerate(times):
            phases[j] += elapsed
    return {'build_ns':build_time,'first_SLV_ns':first,'first_ns':build_time+sum(first),
            'SLV_mean_ns':[v/len(data) for v in phases], 'warm_ns':sum(phases)/len(data),
            'amortized_ns':(build_time+sum(phases))/len(data)}


def stats(names,build,setup,query,verify,data):
    runs = {name:[] for name in names}
    for j in range(3):
        for name in names[j:]+names[:j]:
            runs[name].append(measurements(name,build,setup,query,verify,data))
    out = {}
    for name,rr in runs.items():
        mid = {k:median(r[k] for r in rr) for k in ('build_ns','first_ns','warm_ns','amortized_ns')}
        clear()
        tracemalloc.start()
        idx = build(name)
        resident = tracemalloc.get_traced_memory()[0]
        # Exercise all queries in this separate memory pass to include lazy rows.
        for row in data:
            prep = setup(name,idx,row[0])
            verify(row,query(name,idx,row[0],prep),prep)
        end,peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        out[name] = dict(median=mid,runs=rr,build_heap_bytes=resident,final_traced_bytes=end,
                         peak_traced_bytes=peak,distinct_inputs=len(data))
    for name,obj in out.items():
        cur = obj['median']
        obj['estimated_strict_payback_Q_vs'] = {}
        for other,alt in out.items():
            if other == name:
                continue
            baseline = alt['median']
            saving = baseline['warm_ns']-cur['warm_ns']
            if saving > 0:
                obj['estimated_strict_payback_Q_vs'][other] = max(1,floor((cur['build_ns']-baseline['build_ns'])/saving)+1)
            else:
                obj['estimated_strict_payback_Q_vs'][other] = None
    return out


def audit_cohort(data,low,high):
    scalar,packed = guard_build('scalar masks'),guard_build('tiled windows')
    result = dict(inputs=len(data),factor_hits=0,complete_teeth=0,certified_true_path=0,true_path_steps=0,
                  square_tests=0,wrong_certificates=0)
    for n,q,p in data:
        a = guard('scalar masks',scalar,n,prepare_guard('scalar masks',scalar,n,low,high))
        b = guard('tiled windows',packed,n,prepare_guard('tiled windows',packed,n,low,high))
        check(a == b and a[0] <= p+q <= a[1] and (a[2] is None or a[2] == (q,p)))
        leaf,_,_ = descend(n,low,high,a)
        _,certified,steps = descend(n,low,high,a,teacher=p)
        check(leaf is None or leaf == p)
        result['factor_hits'] += a[2] is not None
        result['complete_teeth'] += leaf == p
        result['certified_true_path'] += certified
        result['true_path_steps'] += steps
        result['square_tests'] += a[3]
    return result


def main():
    if hasattr(os,'sched_getaffinity'):
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    start = clock()
    small,large,all_small = datasets()
    generated = clock()-start
    reference = pair_rows(MODULI)
    def verify_rows(row,ans,rs):
        check(ans == tuple(tbl[r] for tbl,r in zip(reference,rs)))
    names = ['per-inverse','stored inverses','square flags','stored rows']
    row_times = stats(names,row_build,lambda name,idx,n:tuple(n%m for m in MODULI),
                      lambda name,idx,n,rs:row_query(name,idx,rs),verify_rows,large[:256])
    guard_times = {}
    for key,data,low,high in [('broad',small,257,4093),('large',large,2**19,2**20-1)]:
        def verify_guard(row,returned,_):
            n = row[0]
            answer,leaf = returned
            if leaf is not None:
                q,rem = divmod(n,leaf)
                check(rem == 0 and 1<q<leaf and q*leaf == n)
            if answer[2] is not None:
                q,p = answer[2]
                check(1<q<p and q*p == n)
        def run_guard(name,idx,n,prep):
            out = guard(name,idx,n,prep)
            return out,descend(n,low,high,out)[0]
        guard_times[key] = stats(['scalar Euler','scalar masks','tiled windows'],guard_build,
                                 lambda name,idx,n:prepare_guard(name,idx,n,low,high),
                                 run_guard,verify_guard,data)
    audit_start = clock()
    audits = {key:audit_cohort(data,lo,hi) for key,data,lo,hi in [
        ('broad',small,257,4093),('large',large,2**19,2**20-1),('exhaustive',all_small,2048,4093)]}
    audit_ns = clock()-audit_start
    cpu = next((s.split(':',1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines()
                if s.startswith('model name')),platform.processor())
    data = dict(rows=row_times,window=guard_times,audit=audits,sample_generation_ns=generated,
                audit_ns=audit_ns,elapsed_ns=clock()-start,moduli=list(ATLAS_PRIMES),width=WIDTH,
                square_budget_per_end=BUDGET,hardware=dict(cpu=cpu,python=platform.python_version(),
                os=platform.platform(),word_bits=8*struct.calcsize('P'),clock='perf_counter_ns',
                max_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                affinity=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else None))
    print(json.dumps(data,indent=2))


if __name__ == '__main__':
    main()

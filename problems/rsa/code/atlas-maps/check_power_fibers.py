"""Independent finite checks for the theorems and the compressed tooth filter."""
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
from random import Random
from time import perf_counter
import json
import platform
import resource

from power_congruences import (degree_plan, dickson_mod, dyadic_exponent, dyadic_half_sum,
                               power_measurement)
from power_fiber_search import HalfSumIndex, WIDE_PRIMES, RankedHalfSums, search_tooth


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def local_e(n,k,p):
    if p == 2:
        return dyadic_exponent(n,k)
    for ell,universal,e in degree_plan(k):
        if ell == p and (universal or pow(n,k,p) == p-1):
            return e
    return 0


def check_moduli():
    degrees = (1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,27,30,36,48,60)
    cells = rows = 0
    for ell in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,61,67):
        m,e = ell,1
        while m <= 512:
            units = [x for x in range(m) if x%ell]
            for k in degrees:
                values = {u:pow(u,k,m) for u in units}
                unique = [True]*m
                for i,u in enumerate(units):
                    for v in units[i:]:
                        if (1+values[u]*values[v]-values[u]-values[v]) % m:
                            unique[u*v%m] = False
                for r in units:
                    expected = local_e(r,k,ell) >= e
                    require(unique[r] == expected, ('maximal modulus',ell,e,k,r))
                rows += len(units)
                cells += len(units)*(len(units)+1)//2
            m *= ell
            e += 1
    # At higher exponents explicitly find a new conflicting pair at e+1.
    rng = Random(30118)
    witnesses = 0
    for k in (1,2,4,8,16,27,36,60,96,180,252,360):
        for ell in (2,3,5,7,11,13,17,19,31,61):
            for _ in range(3):
                n = rng.randint(3,1<<32)
                n += n%ell == 0
                e = local_e(n,k,ell)
                mod = ell**(e+1)
                for u in range(1, 3*ell**2+1):
                    if u%ell == 0:
                        continue
                    v = n*pow(u,-1,mod)%mod
                    diff = (1+pow(n,k,mod)-pow(u,k,mod)-pow(v,k,mod))%mod
                    if diff:
                        require(diff%(ell**e) == 0, ('too few forced digits',n,k,ell))
                        break
                else:
                    raise AssertionError(('missing sharpness witness',n,k,ell))
                witnesses += 1
    return {'unordered_local_pair_tests':cells,'unit_product_rows':rows,'first_failing_lift_witnesses':witnesses}


def check_collapse():
    cells = 0
    for ell in (3,5,7,11,13,17,19,23):
        m = ell*ell
        qr = {x*x%m for x in range(m)}
        for n in range(1,m):
            if not n%ell:
                continue
            target = (1+pow(n,ell-1,m))%m
            for s in range(m):
                require((dickson_mod(ell-1,s,n,m) == target) == ((s*s-4*n)%m in qr),
                        ('odd collapse',ell,n,s))
                cells += 1
    dyadic = 0
    for n in range(1,64,2):
        for s in range(256):
            all_powers = True
            for k in range(1,49):
                m = 1 << dyadic_exponent(n,k)
                passes = dickson_mod(k,s,n,m) == (1+pow(n,k,m))%m
                all_powers &= passes
                if s%2==0 and dyadic_half_sum(n,s//2):
                    require(passes, ('lost even sum',n,s,k))
            require(all_powers == (s%2==0 and dyadic_half_sum(n,s//2)), ('dyadic collapse',n,s))
            dyadic += 1
    # Test all enforced exponents far above ell^2, including nonliftable tangent cases.
    rng = Random(992611)
    families = 0
    for ell in (3,5,7,11,13,17,19,23,29,31):
        m = ell*ell
        qr = {i*i%m for i in range(m)}
        for _ in range(150):
            n = rng.randrange(1,1<<35)
            n += n%ell == 0
            s = rng.randrange(1,1<<20)
            yes = True
            for k in (*range(1,25),ell-1,(ell-1)*ell,2*(ell-1)*ell**2):
                e = local_e(n,k,ell)
                mod = ell**e
                yes &= dickson_mod(k,s,n,mod) == (1+pow(n,k,mod))%mod
            require(yes == ((s*s-4*n)%m in qr), ('all powers',ell,n,s))
            families += 1
    return {'odd_discriminant_and_Dickson_tests':cells,'dyadic_rows_with_48_degrees':dyadic,
            'higher_odd_degree_vectors':families}


def check_search():
    checks = 0
    for p in (3,5,7,11,13,17,19):
        idx = HalfSumIndex((p,),lift='sparse',dyadic=False,width=p*p)
        dense = HalfSumIndex((p,),lift='dense',dyadic=False,width=p*p)
        m = p*p
        qr = {i*i%m for i in range(m)}
        for n in range(m):
            expected = sum(1<<a for a in range(m) if (a*a-n)%m in qr)
            reduced = idx.prepare(n)
            literal = dense.prepare(n)
            for phase in (0,p-1,m+3):
                shift = phase%m
                cyc = ((expected>>shift) | (expected<<(m-shift))) & ((1<<m)-1)
                require(idx.block(reduced,phase,m) == dense.block(literal,phase,m) == cyc,
                        ('lifted row',p,n,phase))
            if n%p:
                chi = pow(n,(p-1)//2,p)
                count = p*(p-1)//2 if chi != 1 else (p*p-3*p+4)//2
                require(expected.bit_count() == count, ('density',p,n))
            checks += m
    rng = Random(29067)
    ranks = 0
    for width in (1,7,32,256):
        idx = HalfSumIndex((3,5,7),width=width)
        for _ in range(20):
            n = rng.randrange(3,20000)|1
            lo = rng.randrange(100)
            hi = lo+rng.randrange(30,250)
            sieve = RankedHalfSums(n,lo,hi,idx)
            sqs = [(m,{j*j%m for j in range(m)}) for m in (9,25,49)]
            candidates = [a for a in range(lo,hi+1) if dyadic_half_sum(n,a)
                          and all((a*a-n)%m in qr for m,qr in sqs)]
            for a in range(lo-1,hi+2):
                require(sieve.count_through(a) == sum(x<=a for x in candidates),('rank',n,a))
                ranks += 1
            for _ in range(25):
                x,y = sorted(rng.sample(range(lo,hi+1),2))
                part = [c for c in candidates if x<=c<=y]
                require(list(sieve.candidates(x,y,False)) == part and
                        list(sieve.candidates(x,y,True)) == part[::-1], ('ordered support',n,x,y))
    small_primes = [i for i in range(2,256) if all(i%d for d in range(2,isqrt(i)+1))]
    idx = HalfSumIndex(WIDE_PRIMES)
    pairs = 0
    no_index = HalfSumIndex((),dyadic=False,width=32)
    abstentions = 0
    for q,p in combinations(small_primes,2):
        n = p*q
        for budget,shared in ((16,idx),(0,no_index),(1,no_index)):
            out = search_tooth(n,2,257,max_squares=budget,shared=shared,trace=True)
            require(out['square_tests'] <= budget, ('budget',n))
            for x,h in out['trace']:
                require(h is None or h==(p>x),('wrong tooth',n,x,h))
            if out['pair'] is not None:
                require(out['pair']==(q,p),('wrong split',n))
            elif shared is idx:
                raise AssertionError(('unexpected small-domain abstention',n))
            else:
                abstentions += 1
        pairs += 1
    return {'prime_square_cells':checks,'rank_checks':ranks,'small_distinct_prime_pairs':pairs,
            'small_budget_abstentions':abstentions}


if __name__ == '__main__':
    t=perf_counter()
    report={'moduli':check_moduli(),'collapse':check_collapse(),'search':check_search()}
    report['elapsed_s']=perf_counter()-t
    report['hardware']={'cpu':next(line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')),
                        'python':platform.python_version(),'peak_RSS_KiB':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    print(json.dumps(report,indent=2))

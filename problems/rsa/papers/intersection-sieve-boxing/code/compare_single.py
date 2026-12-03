"""Compare exact single-slope completion with the two-slope modular join."""
from math import isqrt
from statistics import median
import sys
from time import perf_counter

from sympy import integer_nthroot
from benchmark_boxing import fixtures
from boxing import ceil_div, intersect_box, marginal, projection_bounds, slope_pair, DEFAULT_MODULI


def single(n, lower, upper):
    mid = (lower+upper)//2
    width = upper-lower+1
    budget = max(1, isqrt(mid**3//(n*width)))
    (a,b), _ = slope_pair(n,mid,budget)
    values = marginal(n, projection_bounds(n,lower,upper,a,b), (a,b), DEFAULT_MODULI, 128)
    if values is None:
        raise ValueError("single projection did not fit the enumerator")
    found = set()
    for s in values:
        delta = s*s-4*a*b*n
        if delta < 0:
            continue
        root = isqrt(delta)
        if root*root != delta:
            continue
        for value in (s-root,s+root):
            d,r = divmod(value,2*a)
            if not r and lower<=d<=upper and n%d==0:
                found.add(d)
    return sorted(found), len(values)


def compare(rows, selected, conditional=False):
    cases = []
    for bits,q,p in rows:
        n = q*p
        low,high = ceil_div(n,(1<<(bits//2))-1), isqrt(n)
        step = 4*int(integer_nthroot(n,6)[0])
        total = (high-low)//step+1
        ids = range(total) if selected is None else [i*(total-1)//(selected-1) for i in range(selected)]
        if conditional:
            ids = [(q-low)//step]
        for i in ids:
            lower=low+i*step
            upper=min(high,lower+step-1)
            cases.append((n,lower,upper, [q] if lower<=q<=upper else []))
    t1,t2=[],[]
    for _ in range(3):
        start=perf_counter()
        independent_tests=0
        for n,lower,upper,want in cases:
            found,count=single(n,lower,upper)
            independent_tests+=count
            assert want==found
        t1.append(perf_counter()-start)
        start=perf_counter()
        pair_tests=square_tests=0
        for n,lower,upper,want in cases:
            out=intersect_box(n,lower,upper)
            assert not out['unresolved'] and out['factors']==want
            pair_tests+=out['pair_tests']
            square_tests+=out['square_tests']
        t2.append(perf_counter()-start)
    print(bits,'boxes',len(cases),'within',sum(bool(want) for *_,want in cases),
          'single square tests',independent_tests,'time_ms',round(1000*median(t1),3),
          'joint pair/square tests',(pair_tests,square_tests),'time_ms',round(1000*median(t2),3))


if __name__=='__main__':
    small=list(fixtures())
    large=[tuple(map(int,l.split())) for l in sys.stdin]
    for bits in (24,32,40):
        compare([r for r in small if r[0]==bits],None)
    for bits in (512,1024,2048,4096):
        selection=[r for r in large if r[0]==bits]
        compare(selection,32)
        compare(selection,32,conditional=True)

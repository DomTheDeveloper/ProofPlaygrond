"""Check the sum window against direct searches and a certified 4096-bit product."""
from itertools import combinations_with_replacement
from math import isqrt
from time import perf_counter
from sum_window import first_sum, recover_doubling, recover_window


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def small():
    primes = [v for v in range(2, 100) if prime(v)]
    checks = 0
    for q,p in combinations_with_replacement(primes, 2):
        n = p*q
        s = p+q
        for low, count in [(s,1),(s-1,1),(s+1,15),(s-3,7),(0,s+2),(n+5,11)]:
            for base in (1,2,n-1,3):
                if base % n == 0:
                    continue
                expected = (q,p) if low <= s < low+count else None
                assert recover_window(n,low,count,base).factors == expected
                assert recover_doubling(n,low,count,base).factors == expected
                checks += 2
    print(f"{checks} interval and adaptive comparisons on 325 semiprimes passed.")


def certified():
    q,p = [(3 << 2046)+(k << 1025)+1 for k in (1208,1643)]
    n = p*q
    for z in (q,p):
        two_part = (z-1) & (1-z)
        if not (two_part > isqrt(z) and pow(3,(z-1)//2,z) == z-1):
            raise RuntimeError("Proth certificate failed")
    low = first_sum(n)
    assert n.bit_length()==4096 and (p-q).bit_length()==1034 and p+q-low==252299
    for search,width in [(recover_window,n.bit_length()**2),(recover_window,1<<18),
                         (recover_doubling,n.bit_length()**2)]:
        start = perf_counter()
        r = search(n,low,width)
        if r.factors != (q,p):
            raise RuntimeError("4096-bit recovery failed")
        print(f"{search.__name__}: {width} sums, {r.windows} windows, {r.babies} babies, "
              f"{r.giants} giant probes, {r.square_tests} square tests, {perf_counter()-start:.3f}s")
    assert recover_window(n,low,252299).factors is None


if __name__ == "__main__":
    small()
    certified()

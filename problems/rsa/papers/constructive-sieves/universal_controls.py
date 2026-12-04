"""Exhaust every semiprime up to a public cutoff; the solver receives only N."""
from collections import Counter
from math import isqrt
from all_semiprimes import ceil_cube_root, solve


def primes_to(n):
    flags = bytearray([1])*(n+1)
    flags[:2] = bytes(2)
    for d in range(2,isqrt(n)+1):
        if flags[d]:
            flags[d*d::d] = bytes((n-d*d)//d+1)
    return [p for p in range(2,n+1) if flags[p]]


def check(bound):
    primes = primes_to(bound//2)
    stages = Counter()
    count = unbalanced_square = max_tests = 0
    slowest = None
    for i,q in enumerate(primes):
        if q*q > bound:
            break
        for j in range(i,len(primes)):
            p = primes[j]
            n = p*q
            if n > bound:
                break
            got = solve(n)
            if (got.pair != (p,q) or
                (got.stage == 'first square' and got.weights_visited != got.square_tests)):
                raise AssertionError((n,p,q,got))
            if p > 2*q and got.stage == 'first square':
                unbalanced_square += 1
            if got.square_tests > max_tests:
                max_tests, slowest = got.square_tests,n
            stages[got.stage] += 1
            count += 1
    print(f"N<={bound} semiprimes={count} stages={dict(stages)} "
          f"unbalanced_first_square={unbalanced_square} max_square_tests={max_tests} at_N={slowest}")


if __name__ == "__main__":
    for n in range(1,10001):
        t = ceil_cube_root(n)
        if not (t-1)**3 < n <= t**3:
            raise AssertionError(n)
    check(1_000_000)
    p, q = 4_203_000_001, 3_091_000_013
    for divisor in primes_to(isqrt(p)):
        if p%divisor == 0 or q%divisor == 0:
            raise AssertionError("invalid 64-bit control")
    big = solve(p*q)
    if big.pair != (p,q):
        raise AssertionError(big)
    print(f"bits=64 N={p*q} trial_divisions={big.trial_divisions} "
          f"square_tests={big.square_tests} multiplier={big.multiplier} factors={big.pair}")

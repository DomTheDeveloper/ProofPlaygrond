from math import isqrt
from random import Random
from certified_regions import certified_interval, certified_windows, integer_roots


def main():
    rng = Random(28020261203)
    for _ in range(1200):
        co = [rng.randint(-30, 30) for _ in range(rng.randint(1, 7))]
        if not any(co):
            co[0] = 1
        lo = rng.randint(-20, 0)
        hi = rng.randint(0, 20)
        want = [z for z in range(lo, hi+1)
                if sum(a*z**k for k, a in enumerate(co)) == 0]
        assert integer_roots(co, lo, hi) == want
    for co, lo, hi, want in [
        ([1], -2, 2, []), ([0, 1], 0, 0, [0]),
        ([0, 0, 1], -2, 2, [0]), ([-1, 2], -2, 2, []),
        ([-4, 0, 1], -2, 2, [-2, 2]), ([1, -4, 4], -2, 2, [])
    ]:
        assert integer_roots(co, lo, hi) == want
    for _ in range(200):
        n = rng.randint(50, 1000)
        X = rng.randint(1, 4)
        centers = [rng.randint(X+2, n-X-1) for _ in range(rng.randint(1, 3))]
        actual = {d for c in centers for d in range(c-X, c+X+1) if n % d == 0}
        status, d = certified_windows(n, centers, X, m=1)
        assert status in {'found', 'empty', 'unknown'}
        assert status != 'empty' or not actual
        assert status != 'found' or d in actual
    n = 781254085156725114137057
    p, q = 796266916699, 981145981043
    lo, hi = 981145134907, 981146075058
    assert p*q == n and lo <= q <= hi
    assert hi-lo+1 == isqrt(isqrt(n))
    assert certified_interval(n, lo, hi, m=1) == ('unknown', None)
    assert certified_interval(n, q-2, q+2) == ('found', q)
    assert certified_interval(n, q+1, q+2) == ('empty', None)
    assert integer_roots([0, 1], -2, 2, cap=0) is None
    print('1206 root checks, 200 independent divisor-window checks, regression and budget checks passed')


if __name__ == '__main__':
    main()

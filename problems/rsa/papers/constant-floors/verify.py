"""Exact certificates for sums of squared rational linear forms. Python 3.9+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt


def constant_floor(forms, ratio_limit=2):
    """Return the universal floor on 1 < p/q < ratio_limit, or None.

    forms is an iterable of rational coefficient pairs (a,b) for a*p+b*q.
    Supply fractions or integers. Endpoints are excluded.
    """
    limit = F(ratio_limit)
    if limit <= 1:
        raise ValueError("ratio_limit must exceed 1")
    A = B = C = F(0)
    for a, b in forms:
        a, b = F(a), F(b)
        A += a*a
        B += 2*a*b
        C += b*b
    mid = (1 + limit)/2
    k = (A*mid + B + C/mid) // 1

    def polynomial(level, r):
        return (A*r + B-level)*r + C

    if min(polynomial(k, 1), polynomial(k, limit)) < 0:
        return None
    if A:
        vertex = (k-B)/(2*A)
        if 1 < vertex < limit and polynomial(k, vertex) < 0:
            return None
    if max(polynomial(k+1, 1), polynomial(k+1, limit)) > 0:
        return None
    if A == C == 0 and B == k+1:
        return None
    return k


def maximum_constant_floor(ratio_limit):
    """Compute floor(4*sqrt(R)/(sqrt(R)-1)**2) without rounding."""
    R = F(ratio_limit)
    if R <= 1:
        raise ValueError("ratio_limit must exceed 1")

    def attainable(k):
        return (k*(R+1))**2 <= R*(2*k+4)**2

    lower, upper = 0, 1
    while attainable(upper):
        lower, upper = upper, 2*upper
    while upper-lower > 1:
        middle = (lower+upper)//2
        if attainable(middle):
            lower = middle
        else:
            upper = middle
    return lower


COORDINATES = {
    'p': (1, 0), 'q': (0, 1), 's': (1, 1), 'h': (1, -1),
    'M': (F(1, 2), F(1, 2)), 'u': (F(1, 2), F(-1, 2)),
}


def difference(x, y):
    a, b = COORDINATES[x]
    c, d = COORDINATES[y]
    return a-c, b-d


def catalogue():
    ordered, all_pairings = Counter(), Counter()
    for a, b, c, d in combinations(COORDINATES, 4):
        for i, (x, y, z, w) in enumerate(((a,b,c,d), (a,c,b,d), (a,d,b,c))):
            value = constant_floor([difference(x, y), difference(z, w)])
            all_pairings[value] += 1
            if i == 0:
                ordered[value] += 1
    assert ordered == {0: 4, 1: 3, 2: 1, 3: 1, None: 6}
    assert all_pairings == {0: 10, 1: 10, 2: 3, 3: 3, None: 19}
    return ordered, all_pairings


def spectrum():
    for prefix in range(1, 257):
        assert maximum_constant_floor(F(prefix+1, prefix)) == 16*prefix*(prefix+1)
    assert maximum_constant_floor(2) == 32
    assert maximum_constant_floor(9) == 3
    assert maximum_constant_floor(100) == 0
    # Choose a rational scale above sqrt(k/55440) by refining a dyadic grid.
    for k in range(33):
        if k == 0:
            assert constant_floor([(F(1, 2), 0)]) == 0
            continue
        den = 1
        while True:
            num = isqrt((k*den*den)//55440) + 1
            if 57122*num*num < (k+1)*den*den:
                break
            den *= 2
        scale = F(num, den)
        assert constant_floor([(99*scale, 140*scale)]) == k
    assert constant_floor([(F(157,66), F(222,66))]) == 32
    assert constant_floor([(F(1,2), F(3,2))], 9) == 3  # both endpoints equal 4
    assert constant_floor([(1, -1)]) == 0
    assert constant_floor([(3, -5)]) is None  # crosses a floor inside the band


def primes_below(n):
    return [p for p in range(2, n) if all(p % d for d in range(2, isqrt(p)+1))]


def arithmetic_checks():
    primes = primes_below(10000)
    small = total = 0
    for i, q in enumerate(primes):
        if q < 5:
            continue
        for j in range(i+1, len(primes)):
            p = primes[j]
            if p >= 2*q:
                break
            n, s = p*q, p+q
            m, u = s//2, (p-q)//2
            assert ((q-s)**2+(m-u)**2)//n == 2
            assert (p*p+q*q-1-n*n) % 576 == 0
            assert (m*m-((n+1)//2)**2) % 144 == 0
            small += p < 4000
            total += 1
    assert (small, total) == (67058, 340301)
    assert gcd((7**2-1)*(5**2-1), (13**2-1)*(11**2-1)) == 576
    squares = {x*x % 144 for x in range(144)}
    counts = Counter()
    for n in range(288):
        if gcd(n, 6) != 1:
            continue
        target = ((n+1)//2)**2 % 144
        classes = {m for m in range(144) if m*m % 144 == target}
        assert classes == {m for m in range(144) if (m*m-n) % 144 in squares}
        counts[len(classes)] += 1
    assert counts == {8: 48, 12: 48}
    products = 0
    for ell in primes_below(200)[1:]:
        Q = {x*x % ell for x in range(1, ell)}
        for n in range(1, ell):
            allowed = {(x*x+(n*pow(x, -1, ell))**2) % ell for x in range(1, ell)}
            assert 2*len(allowed) == len(Q) + (n in Q) + (-n % ell in Q)
            products += 1
    assert products == 4180
    return total, products


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that certificate assertions are enabled.")
    print("Ordered / all pairings:", catalogue())
    spectrum()
    print("Certified floors 0 through 32 and endpoint tests.")
    print("Balanced pairs / prime-modulus product classes:", arithmetic_checks())

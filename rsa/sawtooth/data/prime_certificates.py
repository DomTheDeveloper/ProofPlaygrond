"""Verify the supplied PARI ECPP and terminal Lucas certificates with Python integers."""
import json
from functools import lru_cache
from math import gcd, isqrt, prod

def require(condition, message):
    if not condition:
        raise ValueError(message)

def upper_fourth_root(n):
    floor = isqrt(isqrt(n))
    return floor if floor**4 == n else floor + 1

def add_points(left, right, a, n):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    X, Y = right
    if x == X:
        if (y + Y) % n == 0:
            return None
        require(y == Y, "invalid vertical-line case")
        num, den = 3*x*x + a, 2*y
    else:
        num, den = Y-y, X-x
    # An inverse here certifies that this addition specializes at every prime divisor.
    slope = num*pow(den, -1, n) % n
    third_x = (slope*slope - x - X) % n
    return third_x, (slope*(x-third_x)-y) % n

def scale_point(k, point, a, n):
    answer = None
    while k:
        if k & 1:
            answer = add_points(answer, point, a, n)
        k >>= 1
        if k:
            point = add_points(point, point, a, n)
    return answer

def terminal_verifier(records):
    @lru_cache(None)
    def verify(n):
        if n == 2:
            return
        require(n > 2 and n % 2 == 1, "invalid terminal prime")
        proof = records[str(n)]
        a, factors = proof["base"], proof["factors"]
        require(1 < a < n, "terminal base out of range")
        require(all(2 <= p < n and e > 0 for p,e in factors), "invalid smaller factor")
        require(prod(p**e for p,e in factors) == n-1, "incomplete terminal factorization")
        require(pow(a,n-1,n) == 1, "terminal order does not divide n-1")
        for p, _ in factors:
            verify(p)
            require(gcd(pow(a,(n-1)//p,n)-1,n) == 1, "terminal order is too small")
    return verify

def verify_chain(path, claimed_prime, check_terminal):
    chain = json.loads(path.read_text())
    require(bool(chain), "empty prime certificate")
    expected = claimed_prime
    for n, trace, cofactor, a, point in chain:
        require(n == expected and gcd(n,6)==1, "broken ECPP chain")
        order = n+1-trace
        require(trace**2 < 4*n and cofactor>0 and order%cofactor==0, "invalid order")
        q = order//cofactor
        require(q < n and q > (upper_fourth_root(n)+1)**2, "insufficient ECPP order")
        x, y = (coordinate % n for coordinate in point)
        b = (y*y - x*x*x - a*x) % n
        require(gcd(4*a**3+27*b*b,n) == 1, "singular reduction")
        multiple = scale_point(cofactor,(x,y),a,n)
        require(multiple is not None, "cofactor multiple at infinity")
        require(scale_point(q,multiple,a,n) is None, "point fails its order certificate")
        expected = q
    require(expected <= 1<<64, "missing terminal certificate")
    check_terminal(expected)
    return len(chain)

def proves_composite(n):
    """A divisor or a failed strong probable-prime test is a compositeness proof."""
    for div in range(3,1000,2):
        if n % div == 0:
            return n > div
    odd = n-1
    s = 0
    while odd % 2 == 0:
        s += 1
        odd //= 2
    for base in (2,3,5,7,11,13,17,19,23):
        x = pow(base,odd,n)
        if x in (1,n-1):
            continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1:
                break
        else:
            return True
    return False

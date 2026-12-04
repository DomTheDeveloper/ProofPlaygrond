"""Recover both factors of a semiprime from its product using first weighted midpoints."""
import argparse
from dataclasses import asdict, dataclass
from json import dumps
from math import gcd, isqrt


def ceil_cube_root(n):
    if n < 1:
        raise ValueError("expected a positive integer")
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 < n:
            lo = mid
        else:
            hi = mid
    return hi


def unit_weights(j, cap):
    """Interior weights of the unit slope interval [j,j+1], in depth-first order."""
    stack = [(1,j,1,j+1)]
    while stack:
        a,b,c,d = stack.pop()
        e,f = a+c,b+d
        weight = e*f
        if weight >= cap or a*c*e * b*d*f >= cap**2:
            continue
        yield weight
        stack.append((e,f,c,d))
        stack.append((a,b,e,f))


def weights_through(last, cap):
    for j in range(1,last):
        yield j
        yield from unit_weights(j,cap)
    yield last


@dataclass
class Recovery:
    pair: tuple | None = None
    stage: str | None = None
    trial_divisions: int = 0
    weights_visited: int = 0
    square_tests: int = 0
    multiplier: int | None = None


def solve(n):
    """Return verified factors on every semiprime. Other composite inputs may return any split."""
    if n < 4:
        raise ValueError("expected N >= 4")
    result = Recovery()
    root = isqrt(n)
    if root*root == n:
        result.pair, result.stage = (root,root),"square"
        return result
    limit = ceil_cube_root(n)
    for d in range(2,limit+1):
        result.trial_divisions += 1
        if n%d == 0:
            result.pair, result.stage = (n//d,d),"division"
            return result
    cap = max(2,limit,root//4+1)
    for m in weights_through(limit,cap):
        result.weights_visited += 1
        g = gcd(m,n)
        if 1 < g < n:
            result.pair = tuple(sorted((n//g,g),reverse=True))
            result.multiplier, result.stage = m,"multiplier gcd"
            return result
        t = 4*m*n
        x = 1+isqrt(t-1)
        residual = x*x-t
        y = isqrt(residual)
        result.square_tests += 1
        if y*y == residual:
            g = gcd((x+y)//2,n)
            if 1 < g < n:
                result.pair = tuple(sorted((n//g,g),reverse=True))
                result.multiplier, result.stage = m,"first square"
                return result
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N",type=int)
    args = parser.parse_args()
    if args.N < 4:
        parser.error("N must be at least 4")
    print(dumps(asdict(solve(args.N))))

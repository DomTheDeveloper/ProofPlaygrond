"""Replay the balanced-semiprime sparse menu against an independent finite oracle."""
from functools import lru_cache
from math import gcd, isqrt

from sparse_menu import public_weights, solve


def primes_to(limit):
    flags = bytearray([1])*(limit+1)
    flags[:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return [n for n, present in enumerate(flags) if present]


def balanced_pairs(bits):
    low, high = 1 << (bits-1), (1 << bits)-1
    primes = primes_to(isqrt(2*high))
    for i, q in enumerate(primes):
        if q*q >= high:
            break
        for p in primes[i+1:]:
            if p>2*q or p*q>high:
                break
            if p*q >= low:
                yield p, q


@lru_cache(maxsize=None)
def allocations(weights):
    return [(a, m//a, m) for m in weights for a in range(1,isqrt(m)+1) if m % a == 0]


def earliest(p, q, weights):
    # For m < q every proper split comes from putting p and q on opposite sides.
    # Assigning the larger factor to the smaller coefficient minimizes their sum.
    return min(a*p + b*q - 1 - isqrt(4*m*p*q-1) for a,b,m in allocations(weights))


def menu_sizes():
    for exponent in range(4,19):
        cap = 1 << exponent
        weights = public_weights(cap)
        if weights != sorted(set(weights)) or weights[:2] != [1,2] or weights[-1] >= cap:
            raise AssertionError((cap,weights))
        print(f"cap={cap} weights={len(weights)} max_m={weights[-1]}")


def fixtures():
    # This raw-zero check has a nonzero square discriminant.
    n = 10349
    result = solve(n)
    x = 1+isqrt(4*n*6-1)
    y = isqrt(x*x-4*n*6)
    if (result.pair,result.multiplier,result.offset,x,y) != ((131,79),6,0,499,25):
        raise AssertionError((result,x,y))
    if x*x-4*n*6 != y*y or gcd((x+y)//2,n) != 131:
        raise AssertionError("invalid square witness")
    if solve(n,cap=2).pair is not None or solve(n,count=2,cap=2).pair != (131,79):
        raise AssertionError("bounded checkpoint control")
    # The cap comparison controls worst-case depth. A pruned weight can win on a particular N.
    p,q,cap = 1213,941,64
    full = tuple(range(1,cap+1))
    sparse = tuple(public_weights(cap))
    if (earliest(p,q,full),earliest(p,q,sparse)) != (0,1):
        raise AssertionError("expected different first-splitting offsets at cap 64")
    if solve(p*q,cap=cap).pair is not None or solve(p*q,count=2,cap=cap).pair != (p,q):
        raise AssertionError("sparse miss and subsequent hit")
    print(f"square_witness N={n} m=6 x={x} y={y} factors=131,79")
    print(f"depth_comparison N={p*q} cap={cap} full_offset=0 sparse_offset=1")


def exhaustive(bits):
    products = square_tests = menu_total = max_tests = max_menu = 0
    strict_losses = deepest_sparse = deepest_full = 0
    fixed_cap = 64
    sparse = tuple(public_weights(fixed_cap))
    full = tuple(range(1,fixed_cap+1))
    for p,q in balanced_pairs(bits):
        n = p*q
        result = solve(n)
        if result.pair != (p,q) or result.offset != 0 or result.largest_weight > result.cap:
            raise AssertionError(("default cap",p,q,result))
        products += 1
        square_tests += result.square_tests
        menu_total += result.weights
        max_tests = max(max_tests,result.square_tests)
        max_menu = max(max_menu,result.weights)

        sd, fd = earliest(p,q,sparse), earliest(p,q,full)
        if fd > sd or (4*fixed_cap*sd)**2 >= n:
            raise AssertionError(("fixed-cap bound",p,q,fd,sd))
        # The given count covers all integer offsets strictly below sqrt(N)/(4K).
        guaranteed_count = isqrt(n)//(4*fixed_cap) + 1
        observed = solve(n,count=guaranteed_count,cap=fixed_cap)
        if observed.pair != (p,q) or observed.offset != sd:
            raise AssertionError(("fixed-cap recovery",p,q,sd,observed))
        strict_losses += sd>fd
        deepest_sparse = max(deepest_sparse,sd)
        deepest_full = max(deepest_full,fd)
    print(f"bits={bits} balanced_products={products} default_zero_hits={products} "
          f"square_tests={square_tests} max_tests={max_tests} total_menu_sizes={menu_total} "
          f"max_menu_size={max_menu} fixed_cap={fixed_cap} strict_depth_losses={strict_losses} "
          f"max_sparse_depth={deepest_sparse} max_full_depth={deepest_full}")


if __name__ == "__main__":
    menu_sizes()
    fixtures()
    for width in (16,20):
        exhaustive(width)

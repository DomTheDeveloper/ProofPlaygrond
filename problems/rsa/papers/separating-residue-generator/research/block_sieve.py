"""A deterministic Pollard–Strassen block sieve, with a proper-divisor witness."""
import argparse
import json
from math import gcd, isqrt
from time import perf_counter

from collision_sieve import compact, levels, nonunit_leaf


def factor_block(n, width=None):
    """Search all integers up to width². Default covers all possible least divisors."""
    if n < 2 or (width is not None and width < 1):
        raise ValueError("positive width and an integer N >= 2 required")
    root = isqrt(n)
    full_width = isqrt(root-1) + 1
    width = full_width if width is None else min(full_width, width)
    if n == 4:
        return dict(status="factor", factor=2, cofactor=2, width=width) if width>=2 else dict(status="bounded_miss", width=width)
    from flint import fmpz_mod_poly_ctx
    ring = fmpz_mod_poly_ctx(n)
    # Only one level of the baby product tree is needed at a time.
    start = perf_counter()
    polys = [ring([-i, 1]) for i in range(width)]
    while len(polys)>1:
        parents = [polys[i]*polys[i+1] for i in range(0, len(polys)-1, 2)]
        if len(polys)%2:
            parents.append(polys[-1])
        polys = parents
    build = perf_counter()-start
    ticks = perf_counter()
    # An explicit monic subproduct/remainder tree guarantees fast evaluation over a ring.
    giant_points = [k*width for k in range(1, width+1)]
    giants = levels([ring([-a,1]) for a in giant_points], lambda a,b: a*b)
    remainders = [polys[0] % giants[-1][0]]
    for row in reversed(giants[:-1]):
        remainders = [remainders[k//2] % divisor for k,divisor in enumerate(row)]
    blocks = [int(poly[0]) for poly in remainders]
    evaluate = perf_counter()-ticks
    times = lambda a,b:a*b % n
    tree = levels(blocks,times)
    g = gcd(tree[-1][0],n)
    counts={"gcd_calls":1}
    result = dict(width=width, checked_through=width*width, block_gcd=g,
                  polynomial_build_seconds=build, multipoint_seconds=evaluate)
    if g == 1:
        status="prime" if width*width>=root else "bounded_miss"
        return dict(status=status, **result, **counts)
    b = nonunit_leaf(n,tree,counts)
    giant = giant_points[b]
    candidates = [giant-i for i in range(width)]
    j = nonunit_leaf(n,levels(candidates,times),counts)
    v = candidates[j]
    counts["gcd_calls"] += 1
    d = gcd(n,v)
    if not (1<d<n and n%d==0):
        raise ArithmeticError("returned divisor failed verification")
    return dict(status="factor",factor=d,cofactor=n//d,giant=giant,baby=j,witness=v,
                **result,**counts)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("N",type=lambda s:int(s,0));cli.add_argument("--width",type=int)
    a=cli.parse_args();t=perf_counter()
    result=factor_block(a.N,a.width)
    print(json.dumps(compact(dict(seconds=perf_counter()-t,**result)),indent=2))

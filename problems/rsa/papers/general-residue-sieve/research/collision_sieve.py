"""Exact all-pairs collision sieve over Z/NZ. Install python-flint==0.9.0."""
import argparse
import json
from math import gcd
from time import perf_counter


def levels(leaves, multiply):
    tree = [leaves]
    while len(tree[-1]) > 1:
        row = tree[-1]
        parents = [multiply(row[i], row[i+1]) for i in range(0, len(row)-1, 2)]
        if len(row) % 2:
            parents.append(row[-1])
        tree.append(parents)
    return tree


def nonunit_leaf(n, tree, counts):
    """Find one nonunit leaf, given that the root is a nonunit."""
    slot = 0
    for row in reversed(tree[:-1]):
        slot *= 2
        if slot+1 < len(row):
            counts["gcd_calls"] += 1
            if gcd(n, row[slot]) == 1:
                slot += 1
    return slot


def derivative_values(n, points):
    from flint import fmpz_mod_poly_ctx
    ring = fmpz_mod_poly_ctx(n)
    product_tree = levels([ring([-a, 1]) for a in points], lambda a,b: a*b)
    polys = [product_tree[-1][0].derivative()]
    for row in reversed(product_tree[:-1]):
        polys = [polys[k//2] % divisor for k, divisor in enumerate(row)]
    return [int(poly[0]) for poly in polys]


def unique_indices(values):
    """Keep the first input index for each value, in input order, without hash assumptions."""
    ordered = sorted((value, i) for i,value in enumerate(values))
    unique = []
    for k,(value,i) in enumerate(ordered):
        if k == 0 or value != ordered[k-1][0]:
            unique.append((i,value))
    return sorted(unique)


def solve(n, values):
    """Return an actual pair with proper difference gcd if and only if one exists."""
    if n < 2:
        raise ValueError("modulus must be at least 2")
    entries = unique_indices(a % n for a in values)
    points = [value for _, value in entries]
    s = len(points)
    counts = {"distinct": s, "implicit_pairs": s*(s-1)//2, "gcd_calls": 0}
    if s < 2:
        return {"status":"no_pair", **counts}
    times = lambda a,b: a*b % n
    derivatives = derivative_values(n, points)
    tree = levels(derivatives, times)
    counts["gcd_calls"] += 1
    root_gcd = gcd(n, tree[-1][0])
    if root_gcd == 1:
        return {"status":"no_pair", "discriminant_gcd":1, **counts}
    i = nonunit_leaf(n, tree, counts)
    # The self difference is replaced by 1. Globally duplicate points have been removed.
    deltas = [(points[i]-b) % n if j != i else 1 for j,b in enumerate(points)]
    j = nonunit_leaf(n, levels(deltas, times), counts)
    counts["gcd_calls"] += 1
    d = gcd(n, deltas[j])
    if not 1 < d < n:
        raise ArithmeticError("claimed collision did not return a proper divisor")
    return {"status":"factor", "factor":d, "cofactor":n//d, "indices":[entries[i][0],entries[j][0]],
            "difference":deltas[j], "discriminant_gcd":root_gcd,
            "selected_derivative_gcd_is_full":derivatives[i]==0, **counts}


def power_samples(n, base, width):
    if n < 2 or width < 1 or gcd(n, base) != 1:
        raise ValueError("supply positive width and a base coprime to N")
    small, current = [], 1
    for _ in range(width):
        small.append(current)
        current = current*base % n
    stride = current
    for _ in range(width):
        small.append(current)
        current = current*stride % n
    return small


def power_search(n, bases, width):
    for base in bases:
        g = gcd(base, n)
        if g == n:
            continue
        if g != 1:
            return {"status":"factor", "factor":g, "cofactor":n//g, "source":"base gcd"}
        row = solve(n, power_samples(n, base, width))
        if row["status"] == "factor":
            return {**row, "base":base, "width":width, "source":"collision"}
    return {"status":"exhausted", "width":width}


def compact(obj):
    if isinstance(obj, dict):
        return {k:compact(v) for k,v in obj.items()}
    if isinstance(obj, list):
        return [compact(v) for v in obj]
    if isinstance(obj, int) and obj.bit_length()>64:
        return hex(obj)
    return obj


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("N",type=lambda s:int(s,0))
    g=cli.add_mutually_exclusive_group(required=True)
    g.add_argument("--values",nargs="+",type=lambda s:int(s,0))
    g.add_argument("--bases",nargs="+",type=int)
    cli.add_argument("--width",type=int,default=32)
    opts=cli.parse_args()
    start=perf_counter()
    result=solve(opts.N,opts.values) if opts.values else power_search(opts.N,opts.bases,opts.width)
    print(json.dumps(compact(dict(seconds=perf_counter()-start,**result)),indent=2))

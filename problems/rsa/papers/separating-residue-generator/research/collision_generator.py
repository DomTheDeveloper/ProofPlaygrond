"""Public-input collision search after Harvey, arXiv:2010.05450, Algorithm 4.2.

A positive j_cap limits the number of giant steps per multiplier pair.
Returned divisors are verified for every input. Completeness requires the
hypotheses in harvey_window. Install python-flint and supply collision_sieve.py.
"""
import argparse
from bisect import bisect_left
import json
from math import gcd, isqrt
from operator import mul
from time import perf_counter

from collision_sieve import compact, levels, nonunit_leaf


def recover_weighted_sum(n, a, b, u):
    """Recover a proper divisor if u = a*q + b*p for some n = p*q."""
    delta = u*u - 4*a*b*n
    if delta < 0:
        return None
    d = isqrt(delta)
    if d*d != delta:
        return None
    for twice_aq in (u-d, u+d):
        q, remainder = divmod(twice_aq, 2*a)
        if not remainder and 1 < q < n and n % q == 0 and a*q+b*(n//q) == u:
            return q
    return None


def giant_step_count(n, r, m, ab):
    """Count j >= 0 with j^2 * (4*r*m)^2 * ab < n exactly."""
    return 1 + isqrt((n-1) // ((4*r*m)**2 * ab))


def _row_products(n, babies, giant_values):
    """Evaluate the baby-root polynomial at the giants over Z/nZ."""
    from flint import fmpz_mod_poly_ctx
    ctx = fmpz_mod_poly_ctx(n)
    baby_poly = levels([ctx([-x, 1]) for x in babies], mul)[-1][0]
    giant_tree = levels([ctx([-v, 1]) for v in giant_values], mul)
    remainders = [baby_poly % giant_tree[-1][0]]
    for row in reversed(giant_tree[:-1]):
        remainders = [remainders[j//2] % poly for j, poly in enumerate(row)]
    return [int(poly[0]) for poly in remainders]


def compressed_cross_residues(n, babies, giant_values):
    """Yield a list exposing some proper cross difference exactly when one exists.

    The two sides must be disjoint modulo n (handle global matches first).
    No gcd is used here. Each nonzero row product is emitted as one residue.
    If a row product is zero, its prefix just before the first zero breaks
    the tie and is a guaranteed separator. Processing then stops.
    """
    if n < 2:
        raise ValueError("Require modulus at least two")
    babies = [x % n for x in babies]
    giant_values = [x % n for x in giant_values]
    if not babies or not giant_values:
        return
    sorted_babies = sorted(babies)
    for v in giant_values:
        i = bisect_left(sorted_babies, v)
        if i < len(babies) and sorted_babies[i] == v:
            raise ValueError("Resolve global cross matches before compressing")
    for v, row in zip(giant_values, _row_products(n, babies, giant_values), strict=True):
        if row:
            yield row
            continue
        prefix = 1
        for x in babies:
            candidate = prefix*(v-x) % n
            if candidate == 0:
                yield prefix
                return
            prefix = candidate
        raise ArithmeticError("zero row product was inconsistent with its factors")


def batched_cross(n, babies, giants, counts):
    """Find one proper difference; all full matches must have been removed."""
    values = _row_products(n, babies, [row[0] for row in giants])

    def modular_product(x, y):
        return x*y % n

    value_tree = levels(values, modular_product)
    counts["gcd_calls"] += 1
    if gcd(value_tree[-1][0], n) == 1:
        return None
    h = nonunit_leaf(n, value_tree, counts)
    differences = [(giants[h][0]-x) % n for x in babies]
    i = nonunit_leaf(n, levels(differences, modular_product), counts)
    return h, i, differences[i]


def harvey_window(n, r, m, base=2, *, j_cap=None, route=False):
    """Search all ab <= r, optionally capping the number of j's per pair.

    A 'no_factor' is conclusive for distinguishing primes from distinct-prime
    semiprimes only if the full menu was searched and the smaller factor p,
    if present, satisfies p^2*r >= n. The function checks the base order
    exceeds m before completing the window. It emits no primality claim.
    Fixed r,m,j_cap bound the menu even as the bit length of n increases.
    route=True tests the public power fingerprint at |a-b|. If its gcd is
    n, a true weighted sum must be a global match, so we can omit other
    giant values of this pair from the polynomial phase. This retains
    full-window completeness but may drop fortuitous bounded collisions.
    """
    if n < 3 or r < 1 or m < 1 or (j_cap is not None and j_cap < 1):
        raise ValueError("Require N >= 3, r >= 1, m >= 1, and positive optional j_cap")
    base %= n
    counts = dict(gcd_calls=1, pairs_visited=0, giant_steps=0, exact_matches=0,
                  truncated_pairs=0, baby_steps=0)

    if route:
        counts.update(route_gcd_calls=0, global_only_pairs=0, skipped_giants=0)

    def split(residue, method, **details):
        counts["gcd_calls"] += 1
        factor = gcd(residue, n)
        if not 1 < factor < n:
            raise ArithmeticError("candidate failed proper divisor verification")
        return dict(status="factor", factor=factor, cofactor=n//factor,
                    method=method, residue=residue % n, **details, **counts)

    unit_gcd = gcd(base, n)
    if unit_gcd == n:
        return dict(status="base_not_unit", **counts)
    if unit_gcd != 1:
        return split(base, "base_gcd")

    babies, current = [1], 1
    for i in range(1, m+1):
        current = current*base % n
        counts["baby_steps"] += 1
        counts["gcd_calls"] += 1
        d = gcd(current-1, n)
        if d == n:
            return dict(status="order_too_small", order=i, **counts)
        if d > 1:
            return split(current-1, "baby_order", i=i)
        if i < m:
            babies.append(current)
    inv_stride = pow(current, -1, n)
    sorted_babies = sorted((x,i) for i,x in enumerate(babies))
    # The expensive modular powers for the center depend only on k = ab.
    # Evaluate at most r of them using GMP through FLINT; advance the
    # remaining two factors in alpha^(aN+b-C) by ordinary multiplications.
    from flint import fmpz
    modulus = fmpz(n)
    generator = fmpz(base)
    base_n = int(pow(generator, n, modulus))
    if route:
        fingerprint = base_n * pow(base, -1, n) % n
        fingerprint_power = 1
        global_only = [True]  # h = 0
    center_cache = [None] * (r+1)
    power_an = 1
    giants = []
    for a in range(1, r+1):
        power_an = power_an*base_n % n
        power_b = 1
        for b in range(1, r//a+1):
            counts["pairs_visited"] += 1
            skip_partial = False
            if route:
                h = abs(a-b)
                while len(global_only) <= h:
                    fingerprint_power = fingerprint_power * fingerprint % n
                    counts["gcd_calls"] += 1
                    counts["route_gcd_calls"] += 1
                    d = gcd(fingerprint_power-1, n)
                    if 1 < d < n:
                        return split(fingerprint_power-1, "slope_fingerprint",
                                     h=len(global_only))
                    global_only.append(d == n)
                skip_partial = global_only[h]
                if skip_partial:
                    counts["global_only_pairs"] += 1
            count = giant_step_count(n, r, m, a*b)
            if j_cap is not None and count > j_cap:
                count = j_cap
                counts["truncated_pairs"] += 1
            k = a*b
            if center_cache[k] is None:
                center = 1 + isqrt(4*k*n-1)
                inverse_center = int(pow(pow(generator, center, modulus), -1, modulus))
                center_cache[k] = (center, inverse_center)
            center, inverse_center = center_cache[k]
            power_b = power_b*base % n
            value = (power_an*power_b % n)*inverse_center % n
            for j in range(count):
                counts["giant_steps"] += 1
                loc = bisect_left(sorted_babies, (value, -1))
                if loc < m and sorted_babies[loc][0] == value:
                    i = sorted_babies[loc][1]
                    u = center + j*m+i
                    counts["exact_matches"] += 1
                    candidate = recover_weighted_sum(n, a, b, u)
                    if candidate is not None:
                        return split(candidate, "integer_discriminant", a=a, b=b,
                                     j=j, i=i, weighted_sum=u)
                elif skip_partial:
                    counts["skipped_giants"] += 1
                else:
                    giants.append((value,a,b,j))
                value = value*inv_stride % n

    if giants:
        collision = batched_cross(n, babies, giants, counts)
        if collision is not None:
            h, i, difference = collision
            _, a, b, j = giants[h]
            return split(difference, "partial_collision", a=a, b=b, j=j, i=i)
    return dict(status="no_factor", full_window=(counts["truncated_pairs"] == 0), **counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=lambda s: int(s, 0))
    parser.add_argument("--r", type=int, required=True)
    parser.add_argument("--m", type=int, required=True)
    parser.add_argument("--base", type=int, default=2)
    parser.add_argument("--j-cap", type=int)
    parser.add_argument("--route", action="store_true",
                        help="skip partial work on certified global-only slopes")
    args = parser.parse_args()
    started = perf_counter()
    result = harvey_window(args.N, args.r, args.m, args.base, j_cap=args.j_cap, route=args.route)
    print(json.dumps(compact(dict(seconds=perf_counter()-started, **result)), indent=2))

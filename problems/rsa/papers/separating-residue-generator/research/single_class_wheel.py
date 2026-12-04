"""A primitive weighted window with a maximal single congruence per slope."""
import argparse
from bisect import bisect_left
import json
from math import gcd, isqrt

from collision_generator import batched_cross, harvey_window, primitive_b_range, recover_weighted_sum
from collision_sieve import compact
from generator_preprocess import parameters, prepare


def wheel_modulus(n, a, b):
    """Largest W coprime to N for which a*N/t+b*t is constant on all units mod W.

    Assumptions: gcd(a,b)=1 and gcd(N,6)=1. Only positivity/coprimality checks
    that cannot be enforced cheaply inside the outer loop are omitted here.
    """
    return gcd(8, 2*(3*b-a*(n % 24))) * (3 if (a*(n % 3)+b) % 3 == 0 else 1)


def wheel_window(n, r, m, base=2, *, j_cap=None, factor_floor=None):
    """Return an exact factor, an order failure or the result for the selected budget.

    Completeness of the uncapped marks assumes distinct primes, p<q, p²*r>=N.
    An optional improved lower endpoint for p must be established independently.
    """
    if n < 3 or r < 1 or m < 1 or (j_cap is not None and j_cap < 1):
        raise ValueError("N >= 3 and positive search limits are required")
    if factor_floor is not None and factor_floor < 1:
        raise ValueError("factor floor must be positive")
    counts = dict(baby_steps=0, pairs_visited=0, giant_steps=0, exact_matches=0,
                  truncated_pairs=0, center_powers=0, empty_rows=0, gcd_calls=0)

    def factor(residue, source, **meta):
        counts["gcd_calls"] += 1
        divisor = gcd(n, residue)
        if not 1 < divisor < n:
            raise ArithmeticError("invalid separating residue")
        return dict(status="factor", method=source, residue=residue % n,
                    factor=divisor, cofactor=n//divisor, **meta, **counts)

    if n == 3:
        return dict(status="no_factor", full_window=True, **counts)
    for test in (2, 3, base):
        counts["gcd_calls"] += 1
        if gcd(n, test) != 1:
            if test % n == 0:
                return dict(status="base_not_unit", **counts)
            return factor(test, "wheel_or_base_gcd")
    from flint import fmpz
    base %= n
    stride = pow(base, 24, n)
    babies, beta = [1], 1
    for i in range(1, m+1):
        beta = beta*stride % n
        counts["gcd_calls"] += 1
        counts["baby_steps"] += 1
        d = gcd(beta-1, n)
        if d == n:
            return dict(status="wheel_order_small", order=i, **counts)
        if d > 1:
            return factor(beta-1, "wheel_baby_order", i=i)
        if i < m:
            babies.append(beta)

    lower = max(1+isqrt((n-1)//r), factor_floor or 1)
    upper, difference_limit = isqrt(n-1), isqrt((n-1)//r)
    sorted_babies = sorted((value,i) for i,value in enumerate(babies))
    inv_stride = pow(beta, -1, n)
    generator, modulus = fmpz(base), fmpz(n)
    inv_base = pow(generator, -1, modulus)
    inv_shift = [1]
    for _ in range(23):
        inv_shift.append(inv_shift[-1]*int(inv_base) % n)
    base_n = int(pow(generator, n, modulus))
    power_an = 1
    center_cache = {}
    giants = []
    for a in range(1, isqrt(r)+1):
        power_an = power_an*base_n % n
        denoms = primitive_b_range(n, r, a, lower, upper, difference_limit)
        if not denoms:
            continue
        power_b = int(pow(generator, denoms.start-1, modulus))
        for b in denoms:
            power_b = power_b*base % n
            if gcd(a,b) != 1:
                continue
            counts["pairs_visited"] += 1
            w = wheel_modulus(n, a, b)
            k = a*b
            center = 1 + isqrt(4*k*n-1)
            offset = (a*(n % w)+b-center) % w
            first = center+offset
            top = isqrt(4*k*n+difference_limit*difference_limit)
            if first > top:
                counts["empty_rows"] += 1
                continue
            count = 1+(top-first)//(w*m)
            if j_cap is not None and count > j_cap:
                counts["truncated_pairs"] += 1
                count = j_cap
            if k not in center_cache:
                center_cache[k] = int(pow(inv_base, center, modulus))
                counts["center_powers"] += 1
            start = power_an*power_b % n * center_cache[k] % n * inv_shift[offset] % n
            value = pow(start, 24//w, n)
            for j in range(count):
                counts["giant_steps"] += 1
                loc = bisect_left(sorted_babies, (value, -1))
                if loc < len(babies) and sorted_babies[loc][0] == value:
                    i = sorted_babies[loc][1]
                    u = first + w*(j*m+i)
                    counts["exact_matches"] += 1
                    if u <= top:
                        candidate = recover_weighted_sum(n,a,b,u)
                        if candidate is not None:
                            return factor(candidate, "wheel_discriminant", a=a,b=b,j=j,
                                          i=i,weighted_sum=u,wheel=w)
                else:
                    giants.append((value,a,b,j))
                value = value*inv_stride % n
    if giants:
        hit = batched_cross(n,babies,giants,counts)
        if hit is not None:
            h,i,residue = hit
            _,a,b,j = giants[h]
            return factor(residue,"wheel_partial",a=a,b=b,j=j,i=i,
                          wheel=wheel_modulus(n,a,b))
    return dict(status="no_factor",full_window=counts["truncated_pairs"] == 0,**counts)


def generate_wheel(n):
    """Split every composite N. Reuse the plain primitive window on short wheel order."""
    r,m = parameters(n)
    stage = prepare(n,r,m)
    if stage["status"] != "ready":
        return dict(**stage,r=r,m=m)
    floor = stage["screen_width"]**2 + 1
    run = wheel_window(n,r,m,stage["alpha"],factor_floor=floor)
    short = run.get("order") if run["status"] == "wheel_order_small" else None
    if short is not None:
        run = harvey_window(n,r,m,stage["alpha"],primitive=True,factor_floor=floor)
    if run["status"] == "factor":
        return dict(**run,r=r,m=m,wheel_fallback_order=short)
    if run["status"] == "no_factor" and run["full_window"]:
        return dict(status="prime", r=r,m=m,wheel_fallback_order=short,window=run)
    raise ArithmeticError("uncapped verified window returned an unexpected status")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=lambda text: int(text,0))
    print(json.dumps(compact(generate_wheel(parser.parse_args().N)), indent=2))

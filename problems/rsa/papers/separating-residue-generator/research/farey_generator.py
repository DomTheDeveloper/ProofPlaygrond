"""Balanced Farey-cell collision menu with a complete all-input fallback."""
import argparse
from bisect import bisect_left
import json
from math import gcd, isqrt

from collision_generator import batched_cross, harvey_window, recover_weighted_sum
from collision_sieve import compact
from generator_preprocess import ceil_root, parameters, prepare


def farey_cells(order):
    """Yield adjacent-mediant cells partitioning [1/2,1]; shared endpoints are included twice."""
    if order < 2:
        raise ValueError("Farey order must be at least two")
    a, b = 1, 2
    d = order if order % 2 else order-1
    c = (d+1)//2
    left = (a,b)
    while True:
        right = (a+c,b+d)
        yield (a,b), left, right
        left = right
        if (c,d) == (1,1):
            yield (c,d), left, (1,1)
            return
        k = (order+b)//d
        a,b,c,d = c,d,k*c-a,k*d-b


def upper_at(n, a, b, endpoint):
    e,f = endpoint
    return isqrt((n*(a*f+b*e)**2)//(e*f))


def integer_windows(n, order):
    """Yield exact integer lower and upper bounds for every closed Farey cell."""
    for (a,b), left, right in farey_cells(order):
        center = 1 + isqrt(4*a*b*n-1)
        upper = max(upper_at(n,a,b,left), upper_at(n,a,b,right))
        yield a,b,center,upper


def farey_window(n, order, m, base=2, *, j_cap=None):
    """The full menu finds a factor for distinct primes with 1/2 <= p/q <= 1,
    using a base of order greater than m. A positive j_cap truncates each cell.
    A miss alone is inconclusive for N.
    """
    if j_cap is not None and j_cap < 1:
        raise ValueError("j_cap must be positive")
    if n < 3 or m < 1 or order < 2:
        raise ValueError("require n >= 3, m >= 1, order >= 2")
    base %= n
    counts = dict(gcd_calls=1, baby_steps=0, cells=0, empty_cells=0,
                  giant_steps=0, exact_matches=0, polynomial_giants=0)

    if j_cap is not None:
        counts["truncated_cells"] = 0

    def split(residue, method, **details):
        residue %= n
        d = gcd(n,residue)
        counts["gcd_calls"] += 1
        if not 1 < d < n:
            raise ArithmeticError("invalid separating residue")
        return dict(status="factor", factor=d, cofactor=n//d, residue=residue,
                    method=method, **details, **counts)

    initial = gcd(n,base)
    if initial != 1:
        if initial < n:
            return split(base,"base_gcd")
        return dict(status="base_not_unit", **counts)
    babies, current = [1],1
    for i in range(1,m+1):
        current = current*base % n
        counts["baby_steps"] += 1
        counts["gcd_calls"] += 1
        d = gcd(current-1,n)
        if d == n:
            return dict(status="order_too_small", order=i, **counts)
        if d > 1:
            return split(current-1,"baby_order",i=i)
        if i<m:
            babies.append(current)
    inv_stride = pow(current,-1,n)
    sorted_babies = sorted((v,i) for i,v in enumerate(babies))
    from flint import fmpz
    modulus,generator = fmpz(n),fmpz(base)
    inv_generator = pow(generator,-1,modulus)
    base_n = int(pow(generator,n,modulus))
    powers_an,powers_b = [1],[1]
    for _ in range(order):
        powers_an.append(powers_an[-1]*base_n % n)
        powers_b.append(powers_b[-1]*base % n)
    inverse_centers = [None]*(order*order+1)
    giants = []
    for a,b,center,upper in integer_windows(n,order):
        counts["cells"] += 1
        if upper < center:
            counts["empty_cells"] += 1
            continue
        k = a*b
        if inverse_centers[k] is None:
            inverse_centers[k] = int(pow(inv_generator,center,modulus))
        value = powers_an[a]*powers_b[b] % n * inverse_centers[k] % n
        giant_count = 1+(upper-center)//m
        if j_cap is not None and giant_count > j_cap:
            giant_count = j_cap
            counts["truncated_cells"] += 1
        for j in range(giant_count):
            counts["giant_steps"] += 1
            loc = bisect_left(sorted_babies,(value,-1))
            if loc < m and sorted_babies[loc][0] == value:
                i = sorted_babies[loc][1]
                u = center+j*m+i
                counts["exact_matches"] += 1
                if u <= upper:
                    candidate = recover_weighted_sum(n,a,b,u)
                    if candidate is not None:
                        return split(candidate,"integer_discriminant",a=a,b=b,j=j,i=i,
                                     weighted_sum=u)
            else:
                giants.append((value,a,b,j))
            value = value*inv_stride % n
    counts["polynomial_giants"] = len(giants)
    if giants:
        hit = batched_cross(n,babies,giants,counts)
        if hit is not None:
            h,i,residue = hit
            _,a,b,j = giants[h]
            return split(residue,"partial_collision",a=a,b=b,j=j,i=i)
    if j_cap is not None:
        counts["full_balanced_window"] = counts["truncated_cells"] == 0
    return dict(status="no_factor", **counts)


def generate_farey(n):
    """Use only N. Try the balanced cells and use the full Harvey cover on a miss."""
    r,m = parameters(n)
    order = max(2,ceil_root(n,10))
    preprocessing = prepare(n,r,m)
    if preprocessing["status"] != "ready":
        return dict(**preprocessing,r=r,m=m,farey_order=order)
    alpha = preprocessing["alpha"]
    farey = farey_window(n,order,m,alpha)
    details = dict(preprocessing=preprocessing,farey=farey,r=r,m=m,farey_order=order)
    if farey["status"] == "factor":
        return dict(status="factor", stage="farey_window", factor=farey["factor"],
                    cofactor=farey["cofactor"],residue=farey["residue"],**details)
    if farey["status"] != "no_factor":
        raise ArithmeticError("preprocessed base unexpectedly failed the order test")
    full = harvey_window(n,r,m,alpha)
    details["fallback"] = full
    if full["status"] == "factor":
        return dict(status="factor", stage="harvey_fallback", factor=full["factor"],
                    cofactor=full["cofactor"],residue=full["residue"],**details)
    if full["status"] == "no_factor" and full["full_window"]:
        return dict(status="prime",stage="harvey_fallback",**details)
    raise ArithmeticError("unexpected full-window result")


if __name__ == "__main__":
    from generate import read_integer
    import sys
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N",type=read_integer)
    n = parser.parse_args().N
    print(json.dumps(compact(generate_farey(n)),indent=2))

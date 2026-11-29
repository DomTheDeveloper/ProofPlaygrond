"""Reproduce the error curves, relative bounds and fixed-input checks in the paper."""
import argparse
import json
from decimal import Decimal as D, ROUND_FLOOR, localcontext
from math import gcd, isqrt
from pathlib import Path

EVIDENCE = Path(__file__).resolve().parents[2] / "artifacts" / "factor-error"


def harmonic(lo, hi):
    return 2 * lo * hi / (lo + hi)


def grid(lo, hi, count):
    ratio = ((hi / lo).ln() / count).exp()
    center = harmonic(lo, lo * ratio)
    for _ in range(count):
        yield center
        center *= ratio


def grid_bound(width, count):
    ratio = (width / count).exp()
    return (ratio - 1) / (ratio + 1)


def odd_count(lo, hi):
    return (hi + 1) // 2 - lo // 2


def first_squares(n, count):
    a = isqrt(n - 1) + 1
    mask = {x*x % 4032 for x in range(4032)}
    end = a + count
    v = a*a - n
    while a < end:
        if v % 4032 in mask and isqrt(v)**2 == v:
            raise ValueError(f"Square discriminant at {a}")
        v += 2*a + 1
        a += 1
    return 2 * (isqrt(v - 1) + 1)


def prime_division(n, limit):
    sieve = bytearray(b'\1') * (limit + 1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    primes = [p for p in range(2, limit+1) if sieve[p]]
    return len(primes), [p for p in primes if n % p == 0]


def audit(precision=480):
    with localcontext() as ctx:
        ctx.prec = precision
        cases = json.loads((EVIDENCE / "cases.json").read_text())
        controls = []
        result = {}
        for key, row in cases.items():
            n = int(row["N"])
            b = 1 << 1024
            lo, hi = D(n)/b, D(n).sqrt()
            c = harmonic(lo, hi)
            info = {"bits": n.bit_length(), "harmonic_p": f"{c:.14E}", "q_from_p": f"{D(n)/c:.14E}"}
            if "p" in row:
                p, q = int(row["p"]), int(row["q"])
                assert p*q == n and p < q and p.bit_length() == q.bit_length() == 1024
                controls.append((n, p, c))
                info["p_signed_percent"] = f"{100*(c/p-1):.10f}"
            result[key] = info
        n = int(cases["21"]["N"])
        b = 1 << 1024
        lo, hi = D(n)/b, D(n).sqrt()
        c = harmonic(lo, hi)
        width = (hi/lo).ln()
        frac = grid_bound(width, 2048)
        candidates = [round(x) for x in grid(lo, hi, 2048)]
        odd = odd_count((n+b-2)//(b-1), isqrt(n))
        half = 1/(2*hi)
        sufficient = int((width / ((1+half)/(1-half)).ln()).to_integral_value(rounding=ROUND_FLOOR)) + 1
        yr = D(10)**9*31557600
        primes, divisors = prime_division(n, 2_000_000)
        result["21"].update({
            "harmonic_grid_hits": sum(n % x == 0 for x in candidates),
            "max_relative_percent": f"{100*frac:.12f}", "max_absolute": f"{frac*hi:.12E}",
            "gcd_with_control_products": [gcd(n,m) for m,_,_ in controls],
            "gcd_with_transferred_guesses": [gcd(n,round(c*p/h)) for _,p,h in controls],
            "odd_positions": str(odd), "sufficient_cells_for_rounding_approx": f"{D(sufficient):.15E}",
            "odd_years_at_1e9": f"{D(odd)/yr:.12E}", "grid_years_at_1e9": f"{D(sufficient)/yr:.12E}",
            "trial_prime_count": primes, "trial_prime_hits": divisors, "fermat_heights_checked": 1_000_000,
            "gap_lower_bound": str(first_squares(n, 1_000_000)),
            "fermat_base_2_residue": str(pow(2,n-1,n))})
        assert result["21"]["harmonic_grid_hits"] == 0 and not divisors
        assert result["21"]["gcd_with_transferred_guesses"] == [1,1]
        assert pow(2,n-1,n) != 1
        result["toy_products"] = []
        for n,m in [(43811,43), (2466988879,13770)]:
            b = 1 << ((n.bit_length()+1)//2)
            lo, hi = D(n)/b, D(n).sqrt()
            for index, center in enumerate(grid(lo,hi,m),1):
                candidate = round(center)
                if n % candidate == 0:
                    result["toy_products"].append([n,m,index,candidate,n//candidate])
                    break
            else:
                raise AssertionError(f"No divisor found for {n}")
        result["full_width_percent"] = {str(m): f"{100*grid_bound(D(2).ln()/2,m):.10f}"
                                         for m in (1,18,100,2048)}
        return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--precision", type=int, default=480)
    result = audit(parser.parse_args().precision)
    print(json.dumps(result, indent=2))

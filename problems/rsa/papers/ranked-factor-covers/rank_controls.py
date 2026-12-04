"""Exact finite checks and deterministic N-only rank-cover experiments."""
import argparse
from dataclasses import asdict
import json
from math import gcd, isqrt
from pathlib import Path
from random import Random
from time import perf_counter

from rank_search import center, coverage, open_engine, search


def primes_upto(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for divisor in range(2, isqrt(limit) + 1):
        if prime[divisor]:
            start = divisor**2
            prime[start::divisor] = bytes(1 + (limit-start)//divisor)
    return [i for i in range(2, limit+1) if prime[i]]


def next_prime(value, divisors):
    value = max(3, value | 1)
    while True:
        for p in divisors:
            if p*p > value:
                return value
            if value % p == 0:
                break
        else:
            raise ValueError("insufficient trial-prime table")
        value += 2


def independent_centers(n, count):
    fixed = [1, isqrt(n), isqrt(n//2)]
    if count <= 3:
        return fixed[:count]
    denominator = 2
    while len(fixed) < count:
        for numerator in range(denominator+1, 2*denominator, 2):
            fixed.append(isqrt((n*denominator)//numerator))
            if len(fixed) == count:
                return fixed
        denominator *= 2


def exact_reference(n, uniform=False):
    """Build each raw integer interval as a set and test every padded cell."""
    upper = isqrt(n)
    budget = 1
    while True:
        stage, starts = coverage(n, budget, uniform)
        centers = independent_centers(n, 1 if uniform else budget)
        assert centers == [center(n, i+1) for i in range(len(centers))]
        wanted = {x for x in range(1, upper+1)
                  if any((i+1)*abs(x-c) <= budget*budget for i, c in enumerate(centers))}
        width = stage.width
        assert (width-1)**2 < len(wanted) <= width**2
        expected_starts = {min(1+((x-1)//width)*width, upper-width+1) for x in wanted}
        assert set(starts) == expected_starts
        rectangle = {s+r for s in starts for r in range(width)}
        assert wanted <= rectangle <= set(range(1, upper+1))
        assert stage.covered_positions == len(wanted)
        assert len(starts) <= len(wanted)//width + 2*stage.merged_intervals
        hits = [x for x in rectangle if gcd(x, n) > 1]
        if hits or len(wanted) == upper:
            return bool(hits), budget, any(gcd(x, n) > 1 for x in wanted)
        budget *= 2


def sample_cases():
    table = primes_upto(75000)
    generator = Random(20261203)
    for bits in (40, 48, 64):
        bound = 1 << (bits//2)
        q = next_prime(generator.randrange(3*bound//4, 7*bound//8), table)
        p = next_prime(generator.randrange(q, bound), table)
        assert (p*q).bit_length() == bits
        yield f"seeded-{bits}", p, q
    q = next_prime((1<<30)+12345, table)
    offset = 1+isqrt(isqrt(q**3))
    p = next_prime((3*q+1)//2+offset, table)
    assert (2*p-3*q)**4 >= 16*q**3 and (2*p-3*q)**4 <= 256*q**3
    yield "rank4-family", p, q
    yield "small-factor", 65537, 257
    yield "uniform-favorable", 65537, 31


def direct_certificate(n, q):
    """After factoring, compute the least budget that directly includes q."""
    prefix_budget = 1 + isqrt(q - 2)
    best = (prefix_budget, 1, q - 1)
    for rank in range(2, prefix_budget + 1):
        distance = abs(center(n, rank) - q)
        product = rank * distance
        radius_budget = 1 + isqrt(product - 1) if product else 0
        best = min(best, (max(rank, radius_budget), rank, distance))
    return dict(zip(("budget", "rank", "distance"), best))


def measure(label, p, q, engine):
    n = p*q
    result = {"case": label, "n": n, "p": p, "q": q, "bits": n.bit_length(),
              "rank4_distance": abs(q-center(n, 4))}
    for uniform in (False, True):
        start = perf_counter()
        pair, stages = search(n, engine, uniform)
        elapsed = perf_counter()-start
        assert pair == (p, q)
        final = stages[-1]
        result["uniform" if uniform else "ranked"] = {
            "budget": final.budget, "cumulative_dimensions": sum(s.width+s.columns for s in stages),
            "rows": final.width, "columns": final.columns,
            "cumulative_column_gcds": sum(s.column_gcds for s in stages),
            "cumulative_leaf_gcds": sum(s.leaf_gcds for s in stages),
            "elapsed_seconds": round(elapsed, 6),
            "stages": [asdict(s) for s in stages]}
    result["direct_certificate"] = direct_certificate(n, q)
    return result


def small_controls(limit, engine):
    primes = primes_upto(limit//2)
    total = checks = pad = squares = even = max_budget = 0
    started = perf_counter()
    for j, q in enumerate(primes):
        if q*q > limit:
            break
        for p in primes[j:]:
            n = p*q
            if n > limit:
                break
            hit, budget, direct = exact_reference(n)
            pair, stages = search(n, engine)
            assert hit and pair == (p, q) and stages[-1].budget == budget
            total += 1
            checks += len(stages)
            max_budget = max(max_budget, budget)
            pad += not direct
            even += q == 2
            squares += q == p
    for n in (5, 13, 31, 223, 65537):
        hit, budget, _ = exact_reference(n)
        pair, stages = search(n, engine)
        assert not hit and pair is None and stages[-1].budget == budget
    return {"semiprime_limit": limit, "semiprimes": total, "backend_semiprime_stages": checks,
            "squares": squares, "even": even, "prime_misses": 5, "pad_only_first_hits": pad,
            "maximum_first_budget": max_budget, "elapsed_seconds": round(perf_counter()-started, 6)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("small", "bench"))
    parser.add_argument("--engine", type=Path)
    parser.add_argument("--limit", type=int, default=32768)
    parser.add_argument("--case", action="append")
    args = parser.parse_args()
    with open_engine(args.engine) as eng:
        if args.action == "small":
            print(json.dumps(small_controls(args.limit, eng)), flush=True)
        else:
            for label, p, q in sample_cases():
                if not args.case or label in args.case:
                    print(json.dumps(measure(label, p, q, eng)), flush=True)


if __name__ == "__main__":
    main()

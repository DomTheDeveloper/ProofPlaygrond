#!/usr/bin/env python3
"""Fixed bounded mathematical controls. Byline: Dom the Developer.

No target or size arguments are accepted. This verifies finite examples, not
general factoring efficiency or hardness. The bucket lower bound only applies
to lists using (N mod 2**k, bitlength(N)), with both factors k-bit primes and
witnesses 0 <= x < 2**k. Arbitrary access to full N is outside that hypothesis.
"""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
import json
import platform
import sys


DOMAINS = {
    "ceiling_division": {"numerator": [-40, 40], "denominator": [1, 16]},
    "residue_counts": {"modulus": [1, 12], "endpoints": [-12, 12],
                       "all_residues_and_empty_intervals": True},
    "quotient_envelopes": {"N": [1, 128], "positive_endpoints": [1, 16],
                           "prefix_block_sizes": [1, 2, 4, 8, 16]},
    "box_completion": {"N": [1, 36], "modulus": [1, 6],
                       "positive_endpoints": [1, 4],
                       "all_compatible_residue_pairs": True},
    "product_windows": {"positive_endpoints": [1, 6], "modulus": [1, 16],
                        "all_N_in_product_window": True},
    "worked_example": {"N": 8051, "factor_bits": 7, "box_size": 4, "modulus": 8},
    "prime_buckets": {"k": [4, 12], "prime_range": "2**(k-1) <= q < p < 2**k",
                      "key": ["N modulo 2**k", "bitlength(N)"],
                      "witness_range": "0 <= x < 2**k",
                      "success": "1 < gcd(x,N) < N"},
    "orbit_indices": {"k": [1, 8], "N": "all odd residues modulo 2**k",
                      "seeds": "least unvisited odd residue in each cycle",
                      "targets": "all residues in each cycle",
                      "pair_indices": "0, 1, length//2, length-1"},
    "short_factor_periods": {"k": 8, "prime_range": "3 <= q < p < 256",
                             "L": "2**r for r=0,...,8", "gap_range": "0 < d < 256",
                             "example_N": 6179, "example_L": 2},
    "matching_pair": {"k": 6, "products": [2419, 2867], "seed": 1},
}


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def ceil_div(a, b):
    assert b > 0
    return -((-a) // b)


def count_residue(low, high, residue, modulus):
    assert modulus > 0
    return max(0, (high - residue) // modulus
               - ceil_div(low - residue, modulus) + 1) if low <= high else 0


def values_residue(low, high, residue, modulus):
    first = residue + modulus * ceil_div(low - residue, modulus)
    return range(first, high + 1, modulus)


def envelope(N, low, high):
    assert N > 0 and 0 < low <= high
    return ceil_div(N, high), N // low


def complete_box(N, low_q, high_q, low_p, high_p, r, s, modulus):
    """Enumerate the smaller coordinate set and use unique exact quotients."""
    aq = count_residue(low_q, high_q, r, modulus)
    ap = count_residue(low_p, high_p, s, modulus)
    answers, checks = [], 0
    if aq <= ap:
        for q in values_residue(low_q, high_q, r, modulus):
            checks += 1
            p, remainder = divmod(N, q)
            if remainder == 0 and low_p <= p <= high_p and p % modulus == s:
                answers.append((p, q))
    else:
        for p in values_residue(low_p, high_p, s, modulus):
            checks += 1
            q, remainder = divmod(N, p)
            if remainder == 0 and low_q <= q <= high_q and q % modulus == r:
                answers.append((p, q))
    assert checks == min(aq, ap)
    return sorted(answers), checks


def arithmetic_controls():
    division_cases = residue_cases = narrow_cases = 0
    for a in range(-40, 41):
        for b in range(1, 17):
            c = ceil_div(a, b)
            assert (c - 1) * b < a <= c * b
            division_cases += 1
    for modulus in range(1, 13):
        for residue in range(modulus):
            for low in range(-12, 13):
                for high in range(-12, 13):
                    expected = [x for x in range(low, high + 1) if x % modulus == residue]
                    assert list(values_residue(low, high, residue, modulus)) == expected
                    assert count_residue(low, high, residue, modulus) == len(expected)
                    if 0 <= high - low < modulus:
                        assert len(expected) <= 1
                        narrow_cases += 1
                    residue_cases += 1
    return {"ceiling_cases": division_cases, "residue_count_cases": residue_cases,
            "narrow_interval_uniqueness_cases": narrow_cases, "failures": 0}


def envelope_controls():
    cases = factor_cases = prefix_cases = 0
    for N in range(1, 129):
        for low in range(1, 17):
            for high in range(low, 17):
                a, b = envelope(N, low, high)
                assert (b - a) * low * high <= N * (high - low)
                cases += 1
                for q in range(low, high + 1):
                    if N % q == 0:
                        assert a <= N // q <= b
                        factor_cases += 1
                if a <= b:
                    for block in (1, 2, 4, 8, 16):
                        if a // block == b // block:
                            assert all(p // block == a // block for p in range(a, b + 1))
                            prefix_cases += 1
    return {"interval_and_width_cases": cases, "contained_factor_cases": factor_cases,
            "forced_prefix_cases": prefix_cases, "failures": 0}


def completion_controls():
    intervals = [(lo, hi) for lo in range(1, 5) for hi in range(lo, 5)]
    cases = checks = recovered = successes = 0
    for N in range(1, 37):
        for m in range(1, 7):
            for r in range(m):
                for s in range(m):
                    if r * s % m != N % m:
                        continue
                    for lq, uq in intervals:
                        for lp, up in intervals:
                            got, work = complete_box(N, lq, uq, lp, up, r, s, m)
                            expected = sorted((p, q) for q in range(lq, uq + 1)
                                              for p in range(lp, up + 1)
                                              if p * q == N and q % m == r and p % m == s)
                            assert got == expected
                            assert work == min(count_residue(lq, uq, r, m),
                                               count_residue(lp, up, s, m))
                            cases += 1
                            checks += work
                            recovered += len(got)
                            successes += bool(got)
    return {"compatible_boxes": cases, "quotient_checks": checks,
            "exact_pair_occurrences": recovered, "successful_boxes": successes,
            "failures": 0}


def window_controls():
    intervals = [(lo, hi) for lo in range(1, 7) for hi in range(lo, 7)]
    boxes = certificates = 0
    for lq, uq in intervals:
        for lp, up in intervals:
            lower, upper = lq * lp, uq * up
            for m in range(1, 17):
                if upper - lower >= m:
                    continue
                boxes += 1
                for N in range(lower, upper + 1):
                    for q in range(lq, uq + 1):
                        for p in range(lp, up + 1):
                            if p * q % m == N % m:
                                assert p * q == N
                                certificates += 1
    examples = [
        {"N": 35, "q_interval": [3, 5], "p_interval": [5, 7], "m": 32, "p": 7, "q": 5},
        {"N": 221, "q_interval": [11, 13], "p_interval": [13, 17], "m": 128, "p": 17, "q": 13},
        {"N": 8051, "q_interval": [80, 83], "p_interval": [97, 100], "m": 1024, "p": 97, "q": 83},
    ]
    for c in examples:
        lq, uq = c["q_interval"]
        lp, up = c["p_interval"]
        lower, upper = lq * lp, uq * up
        assert lower <= c["N"] <= upper and upper - lower < c["m"]
        assert lq <= c["q"] <= uq and lp <= c["p"] <= up
        assert c["p"] * c["q"] % c["m"] == c["N"] % c["m"]
        assert c["p"] * c["q"] == c["N"]
        c.update(product_window=[lower, upper], window_width=upper - lower)
    # The strict inequality is necessary, even for two odd semiprime products.
    counterexample = {"N": 21, "q_interval": [3, 5], "p_interval": [7, 17],
                      "m": 64, "candidate_p": 17, "candidate_q": 5,
                      "candidate_product": 85, "product_window": [21, 85], "width": 64}
    lq, uq = counterexample["q_interval"]
    lp, up = counterexample["p_interval"]
    assert lp * lq <= counterexample["N"] <= up * uq
    assert up * uq - lp * lq == counterexample["m"]
    assert lq <= counterexample["candidate_q"] <= uq
    assert lp <= counterexample["candidate_p"] <= up
    assert 85 - 21 == 64 and 85 % 64 == 21 % 64 and 85 != 21
    return {"strict_width_boxes": boxes, "checked_certificates": certificates,
            "positive_examples": examples, "width_equals_m_counterexample": counterexample,
            "failures": 0}


def example_8051():
    N, m = 8051, 8
    q_low, q_high = max(64, ceil_div(N, 127)), isqrt(N)
    assert (q_low, q_high) == (64, 89)
    boxes, pruned, retained, solutions = [], [], [], []
    checks = 0
    for low in range(q_low, q_high + 1, 4):
        high = min(low + 3, q_high)
        a, b = envelope(N, low, high)
        boxes.append({"q_interval": [low, high], "p_envelope": [a, b]})
        for r in (1, 3, 5, 7):
            qs = list(values_residue(low, high, r, m))
            if not qs:
                continue
            assert len(qs) == 1
            q = qs[0]
            s = N * pow(r, -1, m) % m
            ps = list(values_residue(a, b, s, m))
            assert len(ps) <= 1
            exact, cost = complete_box(N, low, high, a, b, r, s, m)
            checks += cost
            if not ps:
                assert not exact and cost == 0
                pruned.append(q)
            for p in ps:
                retained.append({"q": q, "p": p, "product": p * q, "equals_N": p * q == N})
                if p * q == N:
                    solutions.append([p, q])
                    assert exact == [(p, q)]
    assert pruned == [69, 73, 75, 79]
    assert len(retained) == checks == 9 and solutions == [[97, 83]]
    assert 97 // 8 == 100 // 8 == 12
    return {"N": N, "promise": "64 <= q < p <= 127; distinct odd primes",
            "q_envelope": [q_low, q_high], "boxes": boxes, "modulus": m,
            "initial_odd_q_candidates": 13, "discarded_q_candidates": pruned,
            "retained_candidate_pairs": retained, "quotient_checks": checks,
            "exact_solutions": solutions,
            "forced_prefix_example": {"q_interval": [80, 83], "p_envelope": [97, 100],
                                      "floor_p_over_8": 12},
            "claim": "Bounded consistency demonstration, without a scaling claim."}


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def bucket_controls():
    instance_hash, rows = sha256(), []
    for k in range(4, 13):
        m = 1 << k
        primes = [x for x in range(m // 2, m) if is_prime(x)]
        prime_set = set(primes)
        assert all(p % 2 == 1 for p in primes)
        # Exhaust the whole positive witness range once: any multiple of a
        # k-bit prime p below m must be p, since 2*p >= m.
        divisor_checks = 0
        for x in range(1, m):
            divisors = [p for p in primes if x % p == 0]
            assert divisors == ([x] if x in prime_set else [])
            divisor_checks += len(primes)
        buckets = defaultdict(list)
        for q, p in combinations(primes, 2):
            N = p * q
            key = (N % m, N.bit_length())
            assert N.bit_length() in (2 * k - 1, 2 * k)
            buckets[key].append((p, q, N))
            instance_hash.update(encoded([k, p, q, N, *key]) + b"\n")
        gcd_checks = 0
        for (residue, n_bits), pairs in buckets.items():
            endpoints = [x for p, q, _ in pairs for x in (p, q)]
            assert len(endpoints) == len(set(endpoints))
            assert all(N % m == residue and N.bit_length() == n_bits for _, _, N in pairs)
            # Check all possible successful witnesses. Every other positive
            # witness was excluded by the exhaustive divisor check above.
            for x in endpoints:
                hits = 0
                for _, _, N in pairs:
                    d = gcd(x, N)
                    hits += 1 < d < N
                    gcd_checks += 1
                assert hits == 1
            assert all(gcd(0, N) == N for _, _, N in pairs)
            # One endpoint from every pair attains the lower bound.
            assert all(1 < gcd(q, N) == q < N for _, q, N in pairs)
        largest_key = min(buckets, key=lambda key: (-len(buckets[key]), key))
        largest = buckets[largest_key]
        pair_count = len(primes) * (len(primes) - 1) // 2
        assert pair_count == sum(map(len, buckets.values()))
        assert len(buckets) <= m
        pigeonhole_bound = ceil_div(pair_count, m)
        assert len(largest) >= pigeonhole_bound
        histogram = Counter(map(len, buckets.values()))
        rows.append({"k": k, "modulus": m, "prime_count": len(primes),
                     "pair_count": pair_count, "nonempty_bucket_count": len(buckets),
                     "bucket_size_histogram": {str(x): histogram[x] for x in sorted(histogram)},
                     "maximum_bucket_size": len(largest),
                     "example_maximum_bucket_key": list(largest_key),
                     "example_maximum_bucket_pairs": [list(x) for x in largest],
                     "minimum_witness_list_for_maximum_bucket": len(largest),
                     "each_bucket_minimum_list_equals_bucket_size": True,
                     "pigeonhole_lower_bound": pigeonhole_bound,
                     "maximum_endpoint_multiplicity": 1,
                     "exhaustive_positive_witness_divisor_checks": divisor_checks,
                     "endpoint_gcd_checks": gcd_checks})
    return {"scope": DOMAINS["prime_buckets"], "rows": rows,
            "claim": "Exact finite minimum for lists shared by each observation bucket.",
            "excluded_claims": ["No lower bound for selectors using full N.",
                                "No lower bound for unrestricted witness magnitudes.",
                                "No general factoring hardness claim."],
            "prime_pair_records_sha256": instance_hash.hexdigest(), "failures": 0}


def v2_capped(value, k):
    if value == 0:
        return k
    value = abs(value)
    return min(k, (value & -value).bit_length() - 1)


def matrix_product(left, right, m):
    a, b, c, d = left
    e, f, g, h = right
    return ((a * e + b * g) % m, (a * f + b * h) % m,
            (c * e + d * g) % m, (c * f + d * h) % m)


def matrix_action(matrix, x, m):
    a, b, c, d = matrix
    denominator = (c * x + d) % m
    assert denominator % 2 == 1
    return (a * x + b) * pow(denominator, -1, m) % m


def bounded_rank(N, k, seed, target):
    """Lift the orbit index of an ALREADY GIVEN target, only at k <= 8."""
    assert 1 <= k <= 8 and 0 <= N < (1 << k) and N % 2 == 1
    m = 1 << k
    s = v2_capped(N + 1 - (seed - 1) ** 2, k)
    assert target % (1 << s) == seed % (1 << s)
    current, index = seed, 0
    jump = (2 % m, N, 1, 0)
    for bit in range(k - s):
        next_m = 1 << (s + bit + 1)
        if current % next_m != target % next_m:
            current = matrix_action(jump, current, m)
            index += 1 << bit
        assert current % next_m == target % next_m
        jump = matrix_product(jump, jump, m)
    assert current == target
    return index


def orbit_controls():
    rows, instance_hash = [], sha256()
    for k in range(1, 9):
        m = 1 << k
        cycles = targets = step_pairs = rank_pairs = 0
        for N in range(1, m, 2):
            unused = set(range(1, m, 2))
            while unused:
                seed = min(unused)
                orbit, x = [], seed
                while not orbit or x != seed:
                    assert x in unused
                    unused.remove(x)
                    orbit.append(x)
                    x = (2 + N * pow(x, -1, m)) % m
                s = v2_capped(N + 1 - (seed - 1) ** 2, k)
                assert len(orbit) == 1 << (k - s)
                assert set(orbit) == set(range(seed % (1 << s), m, 1 << s))
                for expected, target in enumerate(orbit):
                    recovered = bounded_rank(N, k, seed, target)
                    assert recovered == expected
                    instance_hash.update(encoded([k, N, seed, target, recovered]) + b"\n")
                    targets += 1
                indices = sorted({0, min(1, len(orbit) - 1), len(orbit) // 2, len(orbit) - 1})
                for i, j in combinations(indices, 2):
                    x, y = orbit[i], orbit[j]
                    fx = (2 + N * pow(x, -1, m)) % m
                    fy = (2 + N * pow(y, -1, m)) % m
                    assert v2_capped(fx - fy, k) == v2_capped(x - y, k)
                    step_pairs += 1
                    assert v2_capped(x - y, k) == s + v2_capped(i - j, k)
                    rank_pairs += 1
                cycles += 1
        rows.append({"k": k, "odd_N_residues": m // 2, "cycles": cycles,
                     "target_ranks_recovered": targets, "step_isometry_pairs": step_pairs,
                     "rank_isometry_pairs": rank_pairs})
    return {"scope": DOMAINS["orbit_indices"], "rows": rows,
            "rank_records_sha256": instance_hash.hexdigest(), "failures": 0,
            "claim": "Index recovery for supplied small target states.",
            "excluded_claim": "This does not select a factor endpoint from N."}


def tiny_period(N, seed):
    """Directly count one cycle in the fixed odd-residue domain modulo 256."""
    x = seed
    for period in range(1, 257):
        x = (2 + N * pow(x, -1, 256)) % 256
        if x == seed:
            return period
    raise AssertionError("The fixed finite permutation failed to return.")


def candidate_gaps(L):
    assert L in [1 << r for r in range(9)]
    step = 256 // L
    return [d for d in range(1, 256) if d % step in (2 % step, -2 % step)]


def gap_discriminants(N, gaps):
    """A bounded identity check, only called on the fixed prime-pair catalog."""
    assert 0 < N < 256**2 and all(0 < d < 256 for d in gaps)
    recovered, squares = [], []
    for d in gaps:
        discriminant = d * d + 4 * N
        total = isqrt(discriminant)
        if total * total == discriminant:
            squares.append(d)
            if (total - d) % 2 == 0:
                p, q = (total + d) // 2, (total - d) // 2
                if 1 < q < p < 256:
                    assert p * q == N
                    recovered.append((p, q))
    return recovered, squares


def short_period_controls():
    primes = [x for x in range(3, 256, 2) if is_prime(x)]
    lengths = [1 << r for r in range(9)]
    gaps_by_L = {L: candidate_gaps(L) for L in lengths}
    rows = {L: {"L": L, "gap_step": 256 // L, "candidate_gap_count": len(gaps_by_L[L]),
                "pairs_satisfying_promise": 0, "pairs_not_satisfying_promise": 0,
                "discriminant_checks": 0} for L in lengths}
    for L in lengths:
        assert len(gaps_by_L[L]) <= 2 * L
    instance_hash = sha256()
    pairs_checked = period_checks = 0
    for q, p in combinations(primes, 2):
        N, gap = p * q, p - q
        pp, pq = 256 // gcd(256, gap - 2), 256 // gcd(256, gap + 2)
        assert tiny_period(N, p) == pp
        assert tiny_period(N, q) == pq
        period_checks += 2
        pairs_checked += 1
        instance_hash.update(encoded([N, p, q, pp, pq]) + b"\n")
        for L in lengths:
            promised = min(pp, pq) <= L
            assert promised == (gap in gaps_by_L[L])
            got, _ = gap_discriminants(N, gaps_by_L[L])
            assert got == ([(p, q)] if promised else [])
            rows[L]["pairs_satisfying_promise" if promised else "pairs_not_satisfying_promise"] += 1
            rows[L]["discriminant_checks"] += len(gaps_by_L[L])
    N, L = 6179, 2
    gaps = candidate_gaps(L)
    got, squares = gap_discriminants(N, gaps)
    assert gaps == [2, 126, 130, 254]
    assert squares == [130] and got == [(167, 37)]
    assert (tiny_period(N, 167), tiny_period(N, 37)) == (2, 64)
    regression_pairs, regression_squares = gap_discriminants(15, [2, 14])
    assert regression_squares == [2, 14]
    assert regression_pairs == [(5, 3)]
    return {"scope": DOMAINS["short_factor_periods"], "prime_count": len(primes),
            "pairs_checked": pairs_checked, "direct_factor_period_checks": period_checks,
            "rows": [rows[L] for L in lengths], "factor_period_records_sha256": instance_hash.hexdigest(),
            "example": {"N": N, "k": 8, "L": L, "candidate_gaps": gaps,
                        "square_discriminant_gaps": squares, "recovered_pair": [167, 37],
                        "period_at_p": 2, "period_at_q": 64},
            "nontriviality_regression": {"N": 15, "tested_gaps": [2, 14],
                "square_discriminant_gaps": regression_squares,
                "accepted_pair": [5, 3], "rejected_trivial_pair": [15, 1]},
            "claim": "Conditional recovery for a fixed bounded short-factor-period promise.",
            "excluded_claim": "No way to establish the promise cheaply for arbitrary N is supplied.",
            "failures": 0}


def matching_pair_control():
    cases = [(2419, 59, 41, 41, 10), (2867, 61, 47, 61, 11)]
    m, seed, residue = 64, 1, 51
    orbit, x = [], seed
    while not orbit or x != seed:
        orbit.append(x)
        x = (2 + residue * pow(x, -1, m)) % m
    assert len(orbit) == 16
    rows = []
    all_endpoints = []
    for N, p, q, endpoint, hit_index in cases:
        assert p * q == N and is_prime(p) and is_prime(q)
        assert N % m == residue and N.bit_length() == 12
        hits = [(i, state) for i, state in enumerate(orbit) if 1 < gcd(state, N) < N]
        assert hits == [(hit_index, endpoint)]
        assert bounded_rank(residue, 6, seed, endpoint) == hit_index
        rows.append({"N": N, "p": p, "q": q, "signature": [residue, 12],
                     "factor_endpoint_in_seed_orbit": endpoint, "hit_index": hit_index})
        all_endpoints.extend([p, q])
    assert len(set(all_endpoints)) == 4
    assert max(sum(1 < gcd(x, N) < N for N, *_ in cases) for x in range(m)) == 1
    return {"scope": DOMAINS["matching_pair"], "seed_orbit": orbit, "rows": rows,
            "minimum_shared_witness_list_size": 2, "failures": 0}


def main():
    if not __debug__:
        raise SystemExit("Assertion checks must be enabled; do not run Python with -O.")
    if len(sys.argv) != 1:
        raise SystemExit("This bounded verifier accepts no arguments or target integers.")
    source = Path(__file__).resolve()
    results = {
        "title": "Known-N reversibility: bounded selector controls",
        "byline": "Dom the Developer", "schema_version": 1,
        "status": "all assertions passed", "python_version": platform.python_version(),
        "source_file": source.name, "source_sha256": sha256(source.read_bytes()).hexdigest(),
        "bounded_domains": DOMAINS, "bounded_domains_sha256": sha256(encoded(DOMAINS)).hexdigest(),
        "arithmetic": arithmetic_controls(), "quotient_envelopes": envelope_controls(),
        "residue_box_completion": completion_controls(), "product_windows": window_controls(),
        "worked_example": example_8051(), "restricted_low_bit_buckets": bucket_controls(),
        "inverse_orbit_indices": orbit_controls(),
        "short_factor_periods": short_period_controls(),
        "concrete_matching_pair": matching_pair_control(),
        "limitations": ["Finite checks are not all-width formal proofs.",
                        "No candidate-family construction bound is established.",
                        "No cryptographic-size factoring experiment is performed.",
                        "No novelty claim is made."],
    }
    output = source.with_name("selector-results.json")
    output.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": results["status"], "output": str(output),
                      "source_sha256": results["source_sha256"],
                      "output_sha256": sha256(output.read_bytes()).hexdigest(),
                      "maximum_bucket_sizes": [r["maximum_bucket_size"] for r in
                                                results["restricted_low_bit_buckets"]["rows"]],
                      "orbit_target_checks": sum(r["target_ranks_recovered"] for r in
                                                 results["inverse_orbit_indices"]["rows"])},
                     sort_keys=True))


if __name__ == "__main__":
    main()

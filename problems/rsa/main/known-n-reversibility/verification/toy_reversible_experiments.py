"""Bounded reproducible mathematics experiments; fixed inputs below 65536.

This is a verification script for exact identities and small graphs, not a
cryptographic factoring implementation. All prime operands are below 256.
"""
import json
import sys
from math import gcd, isqrt
from pathlib import Path


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def quotient_set(n):
    m = isqrt(n)
    s = n // (m + 1)
    return list(range(1, m + 1)) + [n // j for j in range(s, 0, -1)]


def quotient_rank(n, x):
    m = isqrt(n)
    count = m + n // (m + 1)
    return x if x <= m else count + 1 - n // x


def quotient_unrank(n, rank):
    m = isqrt(n)
    count = m + n // (m + 1)
    return rank if rank <= m else n // (count + 1 - rank)


def run():
    primes = [x for x in range(3, 256, 2) if is_prime(x)]
    pairs = [(p, q) for p in primes for q in primes if p > q]
    quotient_states_checked = 0
    quotient_cycles_checked = 0
    quotient_sizes = []
    for p, q in pairs:
        n = p * q
        values = quotient_set(n)
        assert values == sorted(set(values))
        assert all(n // (n // x) == x for x in values)
        assert q in values and p in values
        assert [x for x in values if n - x * (n // x) == 0] == [1, q, p, n]
        for i, x in enumerate(values, start=1):
            y = n // x
            assert n - x * y == n - y * (n // y)
            assert quotient_rank(n, x) == i
            assert quotient_unrank(n, i) == x
            assert quotient_rank(n, y) == len(values) + 1 - i
        quotient_states_checked += len(values)
        quotient_cycles_checked += (len(values) + 1) // 2
        quotient_sizes.append(len(values))

    partner_states = 0
    partner_extensions = 0
    branch_counts = {}
    for n in range(1, 256, 2):
        for k in range(1, 9):
            m = 2**k
            counts = 0
            for u in range(1, m, 2):
                v = n * pow(u, -1, m) % m
                assert n * pow(v, -1, m) % m == u
                assert (u * v - n) % m == 0
                for a in [0, 1]:
                    b = (n // m + (u * v) // m + a) % 2
                    assert ((u + a * m) * (v + b * m) - n) % (2 * m) == 0
                    assert ((u + a * m) * (v + (1 - b) * m) - n) % (2 * m) != 0
                    partner_extensions += 1
                counts += 1
                partner_states += 1
            assert counts == 2 ** (k - 1)
            branch_counts[str(k)] = counts

    def mobius_cycle(n):
        modulus = 1 << n.bit_length()
        seen = set()
        orbit = []
        x = 1
        while x not in seen:
            seen.add(x)
            orbit.append(x)
            x = n * pow((x + 2) % modulus, -1, modulus) % modulus
        assert x == 1
        return {"N": n, "modulus": modulus, "orbit": orbit,
                "nontrivial_divisors_in_orbit": [x for x in orbit if 1 < x < n and n % x == 0]}

    def truncated_valuation(d, k):
        return min(k, (abs(d) & -abs(d)).bit_length() - 1) if d else k

    def translated_partner_cycle(n, seed=1):
        modulus = 1 << n.bit_length()
        s = truncated_valuation(n + 1 - (seed - 1)**2, n.bit_length())
        seen = set()
        orbit = []
        x = seed
        while x not in seen:
            seen.add(x)
            orbit.append(x)
            next_x = (2 + n * pow(x, -1, modulus)) % modulus
            assert n * pow((next_x - 2) % modulus, -1, modulus) % modulus == x
            x = next_x
        assert x == seed
        assert len(orbit) == modulus // (2**s)
        assert seen == set(range(seed % (2**s), modulus, 2**s))
        hits = [(i, x) for i, x in enumerate(orbit) if 1 < x < n and n % x == 0]
        gcd_hits = [(i, x, gcd(x, n)) for i, x in enumerate(orbit) if 1 < gcd(x, n) < n]
        if n % 8 == 7 and seed == 1:
            assert all(x % 8 == 1 for x in orbit)
        return {"N": n, "modulus": modulus, "seed": seed, "orbit_length": len(orbit),
                "s_min_valuation_k": s, "reachable_residue": f"{seed % (2**s)} mod {2**s}",
                "first_hit": {"step": hits[0][0], "divisor": hits[0][1]} if hits else None,
                "first_gcd_extraction": {"step": gcd_hits[0][0], "state": gcd_hits[0][1],
                                         "divisor": gcd_hits[0][2]} if gcd_hits else None,
                "orbit": orbit}

    orbit_records = []
    for p, q in pairs:
        if p >= 64:
            continue
        record = translated_partner_cycle(p * q)
        record.pop("orbit")
        record.update({"p": p, "q": q})
        orbit_records.append(record)
    orbit_successes = [x for x in orbit_records if x["first_hit"] is not None]
    orbit_failures = [x for x in orbit_records if x["first_hit"] is None]
    blocked_mod8 = [x for x in orbit_records if x["N"] % 8 == 7 and x["p"] % 8 != 1 and x["q"] % 8 != 1]
    blocked_full_valuation = [x for x in orbit_records
                            if x["p"] % (2**x["s_min_valuation_k"]) != 1
                            and x["q"] % (2**x["s_min_valuation_k"]) != 1]
    assert len(blocked_full_valuation) == len(orbit_failures)

    repaired_seed_records = []
    for p, q in pairs:
        if p >= 64:
            continue
        n = p * q
        seed = 3 if n % 8 == 7 else 1
        record = translated_partner_cycle(n, seed)
        record.pop("orbit")
        record.update({"p": p, "q": q})
        assert record["first_hit"] is not None
        repaired_seed_records.append(record)

    all_seed_states = 0
    all_seed_cycles = 0
    for n in range(1, 128, 2):
        for k in range(1, 9):
            modulus = 1 << k
            visited = set()
            for seed in range(1, modulus, 2):
                if seed in visited:
                    continue
                orbit = []
                x = seed
                while x not in visited:
                    visited.add(x)
                    orbit.append(x)
                    next_x = (2 + n * pow(x, -1, modulus)) % modulus
                    assert n * pow((next_x - 2) % modulus, -1, modulus) % modulus == x
                    x = next_x
                assert x == seed
                s = truncated_valuation(n + 1 - (seed - 1)**2, k)
                assert len(orbit) == 2**(k-s)
                assert set(orbit) == set(range(seed % (2**s), modulus, 2**s))
                for x in orbit:
                    assert truncated_valuation(n + 1 - (x - 1)**2, k) == s
                    assert x % (2**s) == seed % (2**s)
                all_seed_cycles += 1
                all_seed_states += len(orbit)
            assert len(visited) == modulus // 2

    def matrix_mul(a, b, modulus):
        return [[sum(a[i][h] * b[h][j] for h in range(2)) % modulus
                 for j in range(2)] for i in range(2)]

    def matrix_jump(n, modulus, seed, steps):
        result = [[1, 0], [0, 1]]
        current = [[2, n % modulus], [1, 0]]
        while steps:
            if steps & 1:
                result = matrix_mul(result, current, modulus)
            current = matrix_mul(current, current, modulus)
            steps //= 2
        a, b = result[0]
        c, d = result[1]
        return (a * seed + b) * pow((c * seed + d) % modulus, -1, modulus) % modulus

    jump_checks = 0
    for n in [15, 21, 35, 77, 143]:
        modulus = 1 << n.bit_length()
        for seed in [1, 3]:
            for steps in [0, 1, 2, 3, 5, 8, 13, 31, 64, 127]:
                x = seed
                for _ in range(steps):
                    x = (2 + n * pow(x, -1, modulus)) % modulus
                assert matrix_jump(n, modulus, seed, steps) == x
                jump_checks += 1

    erasure_checks = 0
    for p, q in pairs:
        n = p * q
        modulus = 256
        quotient_word = (n // q) % modulus
        first = p ^ quotient_word
        assert first == 0
        assert first ^ quotient_word == p
        erasure_checks += 1

    n = 143
    example = [{"x": x, "partner": n // x, "defect": n - x * (n // x)}
               for x in range(1, isqrt(n) + 1)]
    results = {
        "scope": {"odd_primes": len(primes), "operand_limit_exclusive": 256,
                  "distinct_descending_prime_pairs": len(pairs)},
        "quotient_involution": {"states_checked": quotient_states_checked,
             "cycles_checked": quotient_cycles_checked,
             "minimum_set_size": min(quotient_sizes),
             "maximum_set_size": max(quotient_sizes),
             "all_involution_identity_checks_passed": True,
             "all_divisor_and_defect_checks_passed": True,
             "all_rank_unrank_checks_passed": True},
        "modular_partner": {"odd_N_tested": 128, "widths": list(range(1, 9)),
             "states_checked": partner_states, "extensions_checked": partner_extensions,
             "states_per_N_by_width": branch_counts,
             "all_involution_and_unique_extension_checks_passed": True},
        "quotient_example_N143": example,
        "partner_after_translation_examples": [mobius_cycle(35), mobius_cycle(143)],
        "translated_partner_orbits": {
            "map": "T_N(u) = (2 + N*inverse(u, 2^k)) mod 2^k",
            "inverse": "T_N^-1(v) = N*inverse(v-2, 2^k) mod 2^k",
            "k": "bit_length(N)", "seed": 1,
            "odd_operand_limit_exclusive": 64,
            "pairs_tested": len(orbit_records),
            "successes": len(orbit_successes), "failures": len(orbit_failures),
            "success_definition": "orbit contains a state exactly equal to p or q",
            "gcd_extraction_successes": sum(x["first_gcd_extraction"] is not None for x in orbit_records),
            "gcd_extraction_failures": sum(x["first_gcd_extraction"] is None for x in orbit_records),
            "maximum_successful_gcd_extraction_step": max(x["first_gcd_extraction"]["step"]
                                                         for x in orbit_records if x["first_gcd_extraction"]),
            "all_inverse_checks_passed": True,
            "maximum_orbit_length": max(x["orbit_length"] for x in orbit_records),
            "maximum_successful_first_hit_step": max(x["first_hit"]["step"] for x in orbit_successes),
            "mod8_unreachable_certificate_count": len(blocked_mod8),
            "complete_valuation_unreachable_certificate_count": len(blocked_full_valuation),
            "exact_orbit_length_and_residue_class_checks_passed": True,
            "records": orbit_records,
            "N143_example": translated_partner_cycle(143)
        },
        "general_all_seed_orbit_theorem": {
            "odd_N_tested": 64, "N_limit_exclusive": 128, "widths": list(range(1, 9)),
            "states_checked": all_seed_states, "cycles_checked": all_seed_cycles,
            "inverse_period_and_exact_residue_class_checks_passed": True,
            "cycle_formula": "s=min(k,v2(N+1-(u0-1)^2)); orbit=u0 mod 2^s; length=2^(k-s)"
        },
        "N_only_seed_repair": {
            "rule": "seed=3 if N mod 8 is 7, else seed=1",
            "pairs_checked": len(repaired_seed_records),
            "factor_reached": len(repaired_seed_records),
            "gcd_extraction_successes": sum(x["first_gcd_extraction"] is not None
                                            for x in repaired_seed_records),
            "maximum_first_gcd_extraction_step": max(x["first_gcd_extraction"]["step"]
                                                     for x in repaired_seed_records),
            "maximum_first_hit_step": max(x["first_hit"]["step"] for x in repaired_seed_records),
            "records": repaired_seed_records
        },
        "matrix_binary_powering": {"checks": jump_checks, "all_matched_sequential_iteration": True},
        "quotient_xor_erasure": {"pairs_checked": erasure_checks, "word_width": 8,
            "R_N(p,q)_equals_(0,q)_and_inverse_recovers_p": True}
    }
    out = Path(__file__).with_name("toy_reversible_results.json")
    out.write_text(json.dumps(results, indent=2) + "\n")
    compact = {key: ({k: v for k, v in value.items() if k not in ["records", "N143_example"]}
                     if isinstance(value, dict) else value)
               for key, value in results.items()
               if key not in ["quotient_example_N143", "partner_after_translation_examples"]}
    print(json.dumps(compact, indent=2))


if __name__ == "__main__":
    if len(sys.argv) != 1:
        raise SystemExit("This verifier uses fixed bounded domains and accepts no arguments.")
    if not __debug__:
        raise SystemExit("Assertions must be enabled to run these verification controls.")
    run()

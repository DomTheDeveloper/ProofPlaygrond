"""Reproduce the finite checks in the residue-crossings paper (standard library)."""
import json
import random
import subprocess
import sys
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

from crossings import CHARACTER_BASES, DEFAULT_MODULI, kronecker, lucas_uv_mod, measure_crossings
from geniustree import solve
from public_catalog import public_catalog


def prime_symbol(a, p):
    if p == 2:
        return 0 if a % 2 == 0 else (1 if a % 8 in (1, 7) else -1)
    value = pow(a, (p - 1) // 2, p)
    return -1 if value == p - 1 else value


def direct_lucas(P, Q, k, modulus):
    u, next_u, v, next_v = 0, 1, 2, P
    for _ in range(k):
        u, next_u = next_u, (P * next_u - Q * u) % modulus
        v, next_v = next_v, (P * next_v - Q * v) % modulus
    return u % modulus, v % modulus


def square_counts(bound):
    counts = [0] * (bound + 1)
    for a in range(isqrt(bound) + 1):
        for b in range(isqrt(bound - a*a) + 1):
            counts[a*a + b*b] += (1 if a == 0 else 2) * (1 if b == 0 else 2)
    return counts


def check():
    primes = [p for p in range(2, 200) if all(p % d for d in range(2, isqrt(p) + 1))]
    pairs = list(combinations(primes[1:], 2))
    counts = square_counts(199**2)
    powers = (4, 8, 16, 32, 64, 128)
    observed = {m: {1: set(), 3: set()} for m in powers}
    for p, q in pairs:
        n = p*q
        obs = measure_crossings(n, two_square_steps=None)
        for m in DEFAULT_MODULI:
            assert obs["residues"][str(m)] == ((p % m) * (q % m)) % m
        for a in CHARACTER_BASES:
            assert obs["kronecker"][str(a)] == prime_symbol(a, p) * prime_symbol(a, q)
        assert obs["order_3_character_mod_7"] == ((p*p % 7) * (q*q % 7)) % 7
        assert obs["two_squares"]["value"] == (counts[n] > 0)
        label = obs["under_distinct_odd_prime_promise"]
        assert label["possible_r2"] == [counts[n]]
        assert label["factor_residue_pairs_mod_4"] == [tuple(sorted((p % 4, q % 4)))]
        assert label["sum_mod_4"] == (p + q) % 4
        assert label["possible_sum_mod_8"] == [(p + q) % 8]
        if n % 4 == 1:
            for m in powers:
                observed[m][p % 4].add(n % m)
    for m, sides in observed.items():
        assert sides[1] == sides[3] == set(range(1, m, 4))

    rng = random.Random(20261130)
    for _ in range(1000):
        p, q = rng.sample(primes, 2)
        P, Q, k = rng.randrange(-20, 21), rng.randrange(-20, 21), rng.randrange(201)
        u, v = lucas_uv_mod(P, Q, k, p*q)
        for r in (p, q):
            assert (u % r, v % r) == direct_lucas(P, Q, k, r)
    assert lucas_uv_mod(-3, 0, 0, 1) == (0, 0)
    assert lucas_uv_mod(2, 1, 1 << 256, 64) == (0, 2)
    assert lucas_uv_mod(0, 0, 0, 8) == (0, 2)

    for n in range(1, 201):
        for a in range(-20, 21):
            value, rest = 1, n
            for p in primes:
                while rest % p == 0:
                    value *= prime_symbol(a, p)
                    rest //= p
                if rest == 1:
                    break
            assert kronecker(a, n) == value
    for n in range(2, 1001):
        small = [p for p in primes if p < n and n % p == 0]
        obs = measure_crossings(n, small, two_square_steps=None, trial_bound=199)
        assert obs["two_squares"]["value"] == (counts[n] > 0)
        if (witness := obs["two_squares"]["witness"]) is not None:
            assert sum(x*x for x in witness) == n

    def crossing(n, **kw):
        return solve(n, sieve_index_limit=0, minus3_blocks=0, **kw)["crossings"]

    assert 65 % 128 == 321 % 128
    for n, answer, s in ((65, True, 2), (321, False, 6)):
        result = crossing(n)
        assert result["two_squares"]["value"] is answer
        assert result["under_distinct_odd_prime_promise"]["possible_sum_mod_8"] == [s]
    for n in (2, 17, 25, 45, 105):
        assert crossing(n)["under_distinct_odd_prime_promise"] is None
    for n in (35, 55, 91):
        units = [x for x in range(n) if gcd(x, n) == 1]
        cubes = {pow(x, 3, n) for x in units}
        cubing = crossing(n)["cubing_under_minus3_promise"]
        assert cubing["every_unit_is_a_cube"] == (len(units) == len(cubes))
        assert cubing["possible_kernel_sizes"] == [len(units) // len(cubes)]
    assert crossing(227*233)["cubing_under_minus3_promise"] == {
        "possible_kernel_sizes": [1, 9], "every_unit_is_a_cube": None}
    partial = crossing(229*233, two_square_steps=0)
    assert partial["two_squares"]["value"] is None
    assert partial["under_distinct_odd_prime_promise"]["possible_sum_mod_8"] == [2, 6]
    assert crossing(211*227, two_square_steps=None)["two_squares"]["evidence"] == "complete search"
    assert crossing(65, two_square_steps=1)["two_squares"]["value"] is None
    assert crossing(65, two_square_steps=2)["two_squares"]["witness"] == (1, 8)

    custom = solve(65, sieve_index_limit=0, crossing_moduli=(1, 9, 128), lucas_probe=(3, 2, 5))
    prefix = public_catalog(65, 0, minus3=custom["minus3"])
    assert custom["A_catalog"][:len(prefix)] == prefix
    assert custom["A_catalog"][-1]["value"] == custom["crossings"]["under_distinct_odd_prime_promise"]
    assert custom["crossings"]["residues"] == {"1": 0, "9": 2, "128": 65}
    args = [sys.executable, str(Path(__file__).with_name("geniustree.py")), "65",
            "--lucas", "3", "2", "5", "--two-square-all"]
    for m in (1, 9, 128):
        args.extend(("--crossing-modulus", str(m)))
    cli = json.loads(subprocess.check_output(args))["crossings"]
    assert cli["residues"] == custom["crossings"]["residues"]
    assert cli["lucas"] == custom["crossings"]["lucas"]
    assert (cli["lucas"]["U_mod_N"], cli["lucas"]["V_mod_N"]) == direct_lucas(3, 2, 5, 65)
    assert cli["two_squares"]["witness"] == [1, 8] and cli["two_squares"]["limit"] is None
    for kwargs in ({"crossing_moduli": (0,)}, {"two_square_steps": -1}, {"lucas_probe": (1, -1, -1)}):
        try:
            crossing(65, **kwargs)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid argument: {kwargs}")

    return {"semiprimes": len(pairs), "residue_checks": len(pairs)*len(DEFAULT_MODULI),
            "character_checks": len(pairs)*len(CHARACTER_BASES), "lucas_crt_cases": 1000,
            "small_kronecker_checks": 200*41, "general_two_square_inputs": 999}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))

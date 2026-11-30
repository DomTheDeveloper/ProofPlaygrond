"""Check the atlas integration independently against prime labels and direct square tests."""
from itertools import combinations
from math import isqrt

from eisenstein.observation import measure
from geniustree import primes_through, solve


def direct_points(n):
    points = []
    for b in range(1, isqrt(n // 3) + 1):
        z2 = 4*n - 3*b*b
        z = isqrt(z2)
        if z*z == z2 and (z - b) % 2 == 0:
            a = (z - b) // 2
            if a >= b:
                points.append((a, b))
    return points


def check():
    cases = 0
    for p, q in combinations(primes_through(511)[2:], 2):
        n = p*q
        obs = measure(n, max_blocks=None)
        label = obs["under_semiprime_promise"]
        assert obs["status"] == "decided" and label["prime_residues_mod_3"] == sorted((p % 3, q % 3))
        assert label["sum_mod_3"] == (p + q) % 3
        assert label["minus3_is_square"] == (p % 3 == q % 3 == 1)
        assert obs["representations"] == direct_points(n)
        if obs["representations"]:
            assert obs["factor_pair"] == (p, q) and pow(obs["sqrt_minus3_mod_N"], 2, n) == (-3) % n
        if n < 3000:
            assert label["minus3_is_square"] == any((x*x + 3) % n == 0 for x in range(n))
        cases += 1

    for n, expected_sum in ((91, 2), (55, 1), (35, 0)):
        profile = solve(n, sieve_index_limit=0)
        assert profile["unit_charts"]["3"]["possible_sum_residues_under_semiprime_promise"] == [expected_sum]
        record = next(r for r in profile["A_catalog"] if r["expression"] == "(p+q) mod 3")
        assert record["value"] == {"status": "decided", "value": expected_sum}
    partial = solve(91, minus3_blocks=1)["minus3"]
    assert partial["representations"] == [(9, 1)] and not partial["search"]["complete"]
    assert partial["factor_pair"] is None and partial["under_semiprime_promise"]["minus3_is_square"]
    unknown = solve(227*233, sieve_index_limit=0, minus3_blocks=0)
    assert unknown["minus3"]["status"] == "unknown" and unknown["minus3"]["under_semiprime_promise"] is None
    assert unknown["unit_charts"]["3"]["possible_sum_residues_under_semiprime_promise"] == [1, 2]
    for n in (2, 13, 21, 25, 49, 5*7*11):
        assert solve(n, sieve_index_limit=0)["minus3"]["status"] == "outside_domain"
    assert measure(91, (7, 13), max_blocks=0)["evidence"] == "existing atlas divisor"
    for n in (50851, 57181):
        cube = measure(n, max_blocks=0)
        assert cube["evidence"] == "nonidentity cube root of unity"
        assert cube["under_semiprime_promise"]["sum_mod_3"] == 2
        assert cube["cube_root_of_unity"] != 1 and pow(cube["cube_root_of_unity"], 3, n) == 1
        if cube["factor_pair"]:
            p, q = cube["factor_pair"]
            assert 1 < p <= q and p*q == n
        else:
            assert pow(cube["sqrt_minus3_mod_N"], 2, n) == (-3) % n

    for n in (91, 55, 41449):
        lattice = solve(n, sieve_index_limit=0, minus3_multiplicity=2)["minus3"]
        assert lattice["search"]["complete"] and lattice["representations"] == direct_points(n)
    return cases


if __name__ == "__main__":
    print(f"Verified {check()} semiprimes, bounded searches and both solve(N) backends.")

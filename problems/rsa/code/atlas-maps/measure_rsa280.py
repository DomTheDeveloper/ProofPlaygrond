"""Reproduce the §0 numbers in RSA280-ANALYSIS.md: run our own N-only instruments
on the real RSA-280 modulus and report how much each narrows the factor search.

    python3 measure_rsa280.py

Uses sum_locator (interval + forced residue + residue sieve) and powersum_collapse
(the proven mod-ell^2 square-test equivalence). Everything here is computed from N
alone; it narrows the factor sum S = p+q, never produces a factor.
"""
import json
import os
from math import log2

HERE = os.path.dirname(os.path.abspath(__file__))
N = int(next(c["N"] for c in json.load(open(os.path.join(HERE, "codes",
            "challenge_codes.json")))["codes"] if c["name"] == "RSA-280"))

import sum_locator as SL
import powersum_collapse as PC


def main():
    loc = SL.locate_sum(N)
    iv = loc["interval"]
    print(f"RSA-280: bits_N = {loc['bits_N']}")
    print("--- sum-narrowing instrument (sum_locator.py) ---")
    print(f"  interval  S in [2 sqrt N, 2.1213 sqrt N]  width 2^{iv['width_bits']}")
    print(f"  forced    S = {loc['forced']['residue']} (mod {loc['forced']['modulus']})"
          f"  removes {loc['forced']['removes_bits']} bits (constant in N: "
          f"{loc['free_narrowing_is_constant_in_N']})")
    print(f"  free candidates left (no screen): 2^{loc['free_candidates_bits']}")
    print(f"  residue sieve removes ~{loc['sieve']['removes_bits_if_applied']} more bits "
          f"-- {loc['sieve']['cost']}")
    print("--- power-sum collapse sieve (powersum_collapse.py, proven mod-ell^2) ---")
    prod = 1.0
    for ell in (3, 5, 7, 11, 13, 17, 19):
        a = PC.allowed_sums(N, ell, 2)
        d = len(a) / (ell * ell)
        prod *= d
        print(f"  ell={ell:>2}: {len(a):>3}/{ell*ell:<3} allowed (density {d:.3f})")
    print(f"  cumulative over 7 primes: {prod:.5f}  = ~{-log2(prod):.1f} bits (constant in N)")
    print("\nVerdict: free N-only narrowing of S is ~2 bits; the interval is 2^462.8 "
          "wide and ~2^461 candidate sums remain; the residue / power-sum sieves are "
          "constant-factor filters paid against a sub-exponential screen. No N-only "
          "rule here shrinks the domain below sub-exponential for a balanced modulus.")


if __name__ == "__main__":
    main()

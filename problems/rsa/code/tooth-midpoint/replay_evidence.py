"""Check exported evidence against the original integer and row calculations.

Run python3 code/tooth-midpoint/replay_evidence.py from the RSA collection,
or call this script by absolute path. No site, service or third-party package
is needed. The SQUFOF cohort notebooks have separate reproducibility notes.
"""
import csv
import json
from math import isqrt
from pathlib import Path

import midpoint
from tooth_events import crossings, row_primes


def main():
    root = Path(__file__).resolve().parents[2] / "artifacts" / "tooth-midpoint"
    evidence = json.loads((root / "midpoint.json").read_text())
    n = int(evidence["modulus"])
    assert n == midpoint.RSA_2048
    lo, mid, hi = (int(evidence[key]) for key in ("lower", "midpoint", "upper"))
    cap = (1 << 1024) - 1
    assert (lo, hi) == (isqrt(n) + 1, (cap**2 + n) // (2 * cap))
    assert mid == (lo + hi) // 2
    primes = midpoint.odd_primes_to(evidence["prime_cutoff"])
    models = midpoint.truncations(n, primes)
    for key, size in (("left_count_bounds", mid-lo+1), ("right_count_bounds", hi-mid)):
        assert list(map(int, evidence[key])) == list(midpoint.count_bounds(size, models))
    a, b, remainders, period = midpoint.false_witnesses(n, primes, lo, mid, hi)
    assert [a, b, period] == [int(evidence[k]) for k in ("left_witness","right_witness","period")]
    assert [a % period, b % period] == [int(evidence["residue"])] * 2
    assert remainders == evidence["depths_mod_709"]
    assert ((hi-lo+1) // period).bit_length()-1 == evidence["occupied_dyadic_depth"]
    assert isqrt(n) - max(2, mid-isqrt(mid*mid-n)) + 1 == int(evidence["direct_prefix_terms"])
    expected = []
    for height in (187, 191):
        for hit in crossings(row_primes(100), height):
            expected.append([str(x) for x in (height, hit.row, hit.p, hit.slot, hit.lower_q,
                                             hit.upper_q, hit.left, hit.right, hit.index)])
    with (root / "crossings.csv").open(newline="") as stream:
        actual = csv.reader(stream)
        next(actual)
        assert list(actual) == expected
    for case in json.loads((root / "three-controls.json").read_text()):
        p, q, product = (int(case[key]) for key in ("p","q","N"))
        m, d = (p+q)//2, (p-q)//2
        assert p*q == product and product.bit_length() == 2048
        assert m == isqrt(product)+1 and m*m-product == d*d
        assert str(m) == case["half_sum"] and str(d) == case["half_gap"]
        assert str(((1 << 1024)-p)*((1 << 1024)-q)//(1 << 1024)) == case["carry_floor"]
    cases = json.loads((root / "labeled-cases.json").read_text())
    verified = 0
    for case in cases:
        if case["label"] is None:
            assert case["cofactor"] is None and case["id"] in (12, 21)
        else:
            product, label, cofactor = (int(case[key]) for key in ("N", "label", "cofactor"))
            assert 1 < label < product and divmod(product, label) == (cofactor, 0)
            verified += 1
    assert len(cases) == 15 and verified == 13
    earlier = json.loads((root / "earlier-cases.json").read_text())
    assert len(earlier) == 27
    earlier_verified = [case for case in earlier if case["label"] is not None]
    assert len(earlier_verified) == 15
    for case in earlier_verified:
        product, label, cofactor = (int(case[key]) for key in ("N", "label", "cofactor"))
        assert divmod(product, label) == (cofactor, 0)
    case21 = json.loads((root / "case-21.json").read_text())
    blind = int(case21["N"])
    assert int(case21["root_floor"]) == isqrt(blind)
    assert ((isqrt(blind)+1)**2-blind)%4 == case21["first_depth_mod_4"]
    print("Replayed both finite bounds, both false witnesses, 36 row crossings, "
          "three full-width controls, 28 supplied labels, and the case-21 initial residue.")


if __name__ == "__main__":
    main()

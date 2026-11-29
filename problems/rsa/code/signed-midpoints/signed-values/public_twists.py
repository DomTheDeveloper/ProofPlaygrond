"""Construct all large-cohort characters using public products only."""
import json
from collections import Counter
from pathlib import Path
from math import prod
from characters import at_zero, inert_primes, jacobi, separator

DATA = Path(__file__).resolve().parent/"data"


def main(cohort="holdout"):
    prefix = "" if cohort=="holdout" else cohort+"-"
    cases = json.loads((DATA/(cohort+"-products.json")).read_text())
    rows = {}
    details = {}
    for key, raw in cases.items():
        n = int(raw)
        d = separator(n)
        assert jacobi(d,n) == -1
        if d not in details:
            c=at_zero(d)
            chosen = inert_primes(d, 1026)
            assert chosen[-1] < 2**1023
            details[d] = {"c_numerator": c.numerator, "c_denominator": c.denominator,
                          "number_of_inert_primes":len(chosen), "largest_inert_prime":chosen[-1],
                          "smooth_multiplier":str(hex(abs(d)*prod(chosen)))}
        rows[key] = d
    counts=Counter(rows.values())
    out = {"number_of_products":len(cases), "counts":dict(sorted(counts.items())),
           "character_details":details, "case_to_discriminant":rows}
    (DATA/(prefix+"public-twists.json")).write_text(json.dumps(out,indent=2)+"\n")
    print("Public separator counts",counts)


if __name__=="__main__":
    import sys
    main(sys.argv[1] if len(sys.argv)>1 else "holdout")

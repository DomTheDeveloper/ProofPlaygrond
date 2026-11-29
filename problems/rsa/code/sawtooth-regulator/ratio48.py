"""Reproduce the two independent 48-bit enclosures from the public integer and fixed budgets."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys


def compute(staged_regulator):
    sys.path.insert(0, str(staged_regulator.resolve()))
    from fast_eval import enclose
    from unit_relation import interval_for_relation, regulator_multiple
    from refine import refine

    n = 215291560049347
    analytic = enclose(4*n, max_terms=70_000_000)
    relation = regulator_multiple(n, 500, 20_000)
    if not relation:
        raise ArithmeticError("No certified unit relation")
    _, coefficients = relation
    distance = interval_for_relation(n, coefficients, 100)
    certificate = refine(n, analytic, distance)
    if certificate is None:
        raise ArithmeticError("No certified ratio")
    ratio, lo, hi = certificate
    a = Fraction(analytic["lo"], 1 << analytic["scale"])
    b = Fraction(analytic["hi"], 1 << analytic["scale"])
    c, d = Fraction(distance.lower), Fraction(distance.upper)
    if not (-1 < 3*a-d <= 3*b-c < 1 and ratio == Fraction(1, 3)):
        raise ArithmeticError("Strict interval test failed")
    return {"n": n, "indices": analytic["M"], "weight_calls": analytic["kernel_calls"],
            "coarse_T": [str(a), str(b)], "unit_U": [str(c), str(d)],
            "three_T_minus_U": [str(3*a-d), str(3*b-c)], "T_over_U": str(ratio),
            "refined_T": [str(lo), str(hi)]}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("staged_regulator", type=Path, help="regulator study after running make")
    print(json.dumps(compute(cli.parse_args().staged_regulator), indent=2))


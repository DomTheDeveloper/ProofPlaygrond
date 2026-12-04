"""Generate a separating residue from one integer, and verify the returned factor pair."""
import argparse
import json
from math import gcd
import sys

from collision_sieve import compact
from generator_preprocess import generate


def solve(n, *, route=False, primitive=False, balanced_first=False, farey=False):
    if farey:
        if route or primitive or balanced_first:
            raise ValueError("the Farey search has its own complete fallback")
        from farey_generator import generate_farey
        result = generate_farey(n)
    else:
        result = generate(n, route=route, primitive=primitive, balanced_first=balanced_first)
    if result["status"] == "factor":
        p, q = sorted((result["factor"], result["cofactor"]))
        if gcd(n, result["residue"]) != result["factor"] or p*q != n:
            raise ArithmeticError("separating residue did not verify")
        if p % 2 and q % 2:
            h, d = (p+q)//2, (q-p)//2
            result["factor_pair_coordinates"] = {"green": [h,d], "orange": [d,h]}
    return result


def read_integer(text):
    text = text.strip()
    if text.lower().startswith(("0x", "0b", "0o")):
        return int(text, 0)
    return int(text, 10)


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=read_integer)
    parser.add_argument("--farey", action="store_true", help="search the balanced Farey cells, then use the complete fallback")
    parser.add_argument("--primitive", action="store_true", help="use coprime oriented weights and exact trace clipping")
    parser.add_argument("--balanced-first", action="store_true", help="try the complete balanced-input menu before its complement")
    parser.add_argument("--route", action="store_true", help="classify multiplier slopes by a public gcd")
    args = parser.parse_args()
    if args.N < 2:
        parser.error("N must be an integer at least 2")
    if args.farey and (args.primitive or args.balanced_first or args.route):
        parser.error("--farey selects its own search and cannot be combined with the other mode flags")
    result = solve(args.N, route=args.route, primitive=args.primitive,
                   balanced_first=args.balanced_first, farey=args.farey)
    print(json.dumps(compact(result), indent=2))

"""Determine which side of a numerical cut contains the larger prime, when certified."""
import argparse
import json
from fractions import Fraction
from math import gcd, isqrt

from followup import menu
from membership import classify_child, from_interval


def decide(n, lower, upper, cut, multipliers, max_terms, supplied=None):
    from fast_eval import enclose, plan

    if n < 15 or n % 2 == 0 or isqrt(n)**2 == n:
        raise ValueError("expected a product of distinct odd primes")
    if not lower <= cut < upper:
        raise ValueError("the cut must be inside the supplied parent")
    attempts = []
    for multiplier in multipliers:
        divisor = gcd(n, multiplier)
        if 1 < divisor < n:
            result = dict(outcome="factor", divisor=divisor)
        elif n * multiplier % 4 != 3 or divisor != 1:
            continue
        else:
            if supplied is None:
                endpoint = plan(4 * n * multiplier, 0)[0]
                if endpoint > max_terms:
                    attempts.append(dict(multiplier=multiplier,outcome="analytic_budget",cutoff=str(endpoint)))
                    continue
                enclosure = enclose(4*n*multiplier,0,max_terms=max_terms)
                scale = 1 << enclosure["scale"]
                lo,hi = Fraction(enclosure["lo"],scale), Fraction(enclosure["hi"],scale)
            else:
                lo,hi = supplied
            result = from_interval(n,multiplier,lo,hi)
            result.update(interval_lower=str(lo), interval_upper=str(hi))
        left = classify_child(n,lower,cut,result,multiplier)
        right = classify_child(n,cut+1,upper,result,multiplier)
        attempts.append(dict(multiplier=multiplier,left=left,right=right,**result))
        if left == right == "out":
            raise ValueError("the supplied parent excludes the larger factor")
        if left == "in" or right == "out":
            return dict(direction="left", attempts=attempts)
        if right == "in" or left == "out":
            return dict(direction="right", attempts=attempts)
    return dict(direction="unknown", attempts=attempts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int)
    parser.add_argument("lower", type=int,help="first candidate in a parent known to contain the larger factor")
    parser.add_argument("upper", type=int,help="last candidate, inclusive")
    parser.add_argument("--cut",type=int,help="last candidate in the left half, default arithmetic midpoint")
    group=parser.add_mutually_exclusive_group()
    group.add_argument("--multiplier",type=int,help="one squarefree multiplier, at most two prime factors, through 4093")
    group.add_argument("--sweep",type=int,default=61,help="try the public multipliers up to this limit, at most 4093")
    parser.add_argument("--interval",nargs=2,metavar=("LOWER","UPPER"),help="supply a certified enclosure of a positive regulator multiple")
    parser.add_argument("--max-terms",type=int,default=10000000,help="cap the direct analytic cutoff for each attempted multiplier")
    args=parser.parse_args()
    if args.interval and args.multiplier is None:
        parser.error("a supplied interval requires its explicit multiplier")
    limit=args.multiplier if args.multiplier is not None else args.sweep
    if not 1<=limit<=4093:parser.error("the benchmark multiplier limit is 1 to 4093")
    ms=[m for m,_ in menu(limit) if args.multiplier is None or m==args.multiplier]
    if not ms:parser.error("multiplier must be odd and squarefree with at most two prime factors")
    cut=(args.lower+args.upper)//2 if args.cut is None else args.cut
    print(json.dumps(decide(args.N,args.lower,args.upper,cut,ms,args.max_terms,
                            list(map(Fraction,args.interval)) if args.interval else None),indent=2))

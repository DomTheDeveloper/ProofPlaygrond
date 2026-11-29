"""Command-line entry point, with plans available at any supported input size."""
import argparse
import json
from dataclasses import asdict
from math import isqrt
from factor_bands import factor_limits, first_half_test, log_midpoint
from range_product import odd_interval, range_factor


def main():
    parser=argparse.ArgumentParser(description="Exact factor-band arithmetic for odd, full-width products of two distinct equal-bit primes.")
    parser.add_argument("N",type=int)
    parser.add_argument("--method",choices=("plan","sign","factor"),default="plan")
    parser.add_argument("--depth",type=int,default=5,help="bisections within each half for the sign test")
    parser.add_argument("--checks",type=int,default=65536,help="maximum admissible sum levels to test")
    parser.add_argument("--max-block",type=int,default=262144,help="largest polynomial block side to materialize for full factor recovery")
    args=parser.parse_args()
    n=args.N
    bits=n.bit_length()//2
    try:
        lo,hi=factor_limits(n,bits)
    except ValueError as exc:
        parser.error(str(exc))
    if min(args.depth,args.checks,args.max_block)<0:
        parser.error("depth, checks and max-block must be nonnegative")
    _,width=odd_interval(n,lo,hi)
    block=1<<isqrt(max(0,width-1)).bit_length()
    if args.method=="sign":
        result=asdict(first_half_test(n,bits,args.depth,args.checks))
        result["direction"] = {True:"above",False:"at or below",None:"undetermined"}[result["above"]]
    elif args.method=="factor" and block<=args.max_block:
        p,q=range_factor(n,bits)
        result={"p":p,"q":q,"verified":p*q==n}
    else:
        result={"p_min":lo,"p_max":hi,"floor_geometric_midpoint":log_midpoint(n,bits),
                "odd_positions":width,"block_side":block}
        if args.method=="factor":
            result["status"]="planned block exceeds the configured --max-block"
    print(json.dumps(result,indent=2))

if __name__=="__main__":
    main()

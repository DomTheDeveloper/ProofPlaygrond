"""Run the bounded public tests or decode explicitly provided quadratic hints."""
import argparse
import json
from math import isqrt
from pathlib import Path

from decoder import balanced_bounds, from_directions, recover
from public import BASES, propose, schedule, split_boundary
from signature import split_sum


def public_factor(N):
    if N < 4:
        raise ValueError("a semiprime input must be at least four")
    for ell in (2, *BASES):
        if ell < N and N % ell == 0:
            return (max(ell, N//ell), min(ell, N//ell)), "small divisor"
    square = isqrt(N)
    if square*square == N:
        return (square, square), "square"
    hits = split_boundary(N)
    if hits:
        h, d = next(iter(hits.values()))
        return (max(d, N//d), min(d, N//d)), f"boundary, shift {h}"
    if balanced_bounds(N)[0] <= 2*max(x[2] for x in schedule()):
        return None, "no boundary hit"
    try:
        _, selected = propose(N)
    except ValueError as error:
        return None, str(error)
    divisors, info = recover(N, from_directions(N,selected), errors=8)
    if divisors:
        d = divisors[0]
        return (max(d, N//d), min(d, N//d)), "public quadratic proposals"
    return None, info["status"] + ", no divisor"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("N",type=int,nargs="?",help="positive integer input")
    cli.add_argument("--example",choices=("13","14","15"))
    cli.add_argument("--supplied-hints",action="store_true",help="use the factor-derived equations for this example")
    cli.add_argument("--structured",action="store_true",help="use only the public product of the irrational-ratio control")
    cli.add_argument("--sum-search",action="store_true",help="public binary search on the balanced sum interval")
    cli.add_argument("--table-limit",type=int,default=100000,help="maximum baby entries for --sum-search")
    args=cli.parse_args()
    if sum((args.N is not None, bool(args.example),args.structured)) != 1:
        cli.error("choose a number, --example, or --structured")
    if args.supplied_hints and args.sum_search:
        cli.error("choose one search method")
    if args.supplied_hints and not args.example:
        cli.error("--supplied-hints requires an example")
    root=Path(__file__).resolve().parent
    if args.structured:
        N=int((root/'data/structured-N.txt').read_text())
    elif args.example:
        N=next(int(r["N"]) for r in json.loads((root/"data/examples.json").read_text()) if str(r["label"])==args.example)
    else:
        N=args.N
    if args.sum_search:
        try:
            pair,path,entries=split_sum(N,args.table_limit)
            method=dict(sum_search_path=path,maximum_baby_entries=entries)
        except ValueError as error:
            pair,method=None,str(error)
    elif args.supplied_hints:
        panel=json.loads((root/"data/unsigned.json").read_text())[args.example]
        ds, info=recover(N,from_directions(N,panel),errors=8)
        pair=(N//ds[0],ds[0]) if ds else None
        method=info["status"]
    else:
        pair,method=public_factor(N)
    if pair is not None:
        assert pair[0]*pair[1]==N and min(pair)>1
    print(json.dumps(dict(factors=pair,method=method)))


if __name__=="__main__":
    main()

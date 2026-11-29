"""Run both tested single-product searches on a balanced semiprime."""
import argparse
import json
from pathlib import Path
from dyadic_search import search as dyadic
from ratio_search import search as rational

HERE=Path(__file__).resolve().parent

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("N",help="Decimal product, or 'number-15' for the included challenge")
    ap.add_argument("--all-records",action="store_true",help="Search all record approximations to the first cut")
    args=ap.parse_args()
    n=int((json.loads((HERE/"number-15.json").read_text())["n"]) if args.N=="number-15" else args.N)
    if n<=1 or n%2==0:
        raise ValueError("This experiment expects an odd balanced semiprime")
    first=rational(n,HERE/"ratio_sieve",384,1<<33)
    second=None
    if first["answer"]:
        p,q=first["answer"]["p"],first["answer"]["q"]
    else:
        second=dyadic(n,8192,1<<43,HERE/"weighted_wheel",args.all_records)
        if second["answer"]:p,q=second["answer"]
        else:p=q=None
    if p is not None:assert 1<q<=p and p*q==n
    print(json.dumps(dict(n=n,status="factored" if p else "unresolved",p=p,q=q,
                          ratio_search=first,valuation_search=second),indent=2))

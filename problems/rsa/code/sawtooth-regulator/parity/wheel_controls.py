"""Check the square-sieve search on the four constructed products with a known weighted relation."""
import argparse
import json
from pathlib import Path
from math import isqrt
from blind_lines import select_slope
from valuation_scan import HERE,run

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("executable",type=Path)
    args=ap.parse_args()
    data={}
    for file in sorted(HERE.glob("case-line-*.json")):
        row=json.loads(file.read_text())
        n=row["n"]
        u,v=select_slope(n,(isqrt(n)+(1<<1024))//2)
        result=run(n,u,v,495,args.executable.resolve(),4)
        pairs=[(h["p"],h["q"]) for c in result["classes"] for h in c["factors"]]
        assert pairs==[(row["p"],row["q"])]
        data[row["label"]]=result
        print(row["label"],result["total_square_hits"],result["total_gmp_checks"],flush=True)
    (HERE/"wheel-controls.json").write_text(json.dumps(data,indent=2)+"\n")

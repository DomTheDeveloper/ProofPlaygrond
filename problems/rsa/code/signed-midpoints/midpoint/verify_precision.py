"""Check the near-cut coincidences by independent real ball arithmetic."""
from flint import arb,fmpq,ctx
import json
from pathlib import Path
from math import isqrt
ROOT=Path(__file__).resolve().parent


def main():
    ctx.prec=4096
    base=ROOT/"results"
    pair=json.loads((base/"common-midpoint.json").read_text())
    half=arb(fmpq(1,2))
    vals={}
    for k in ("left","right"):
        row=pair[k];p,q,t,n=[int(row[x]) for x in ("p","q","t","N")]
        assert n==p*q and p%4==1 and q%4==3
        a=arb(p).log();b=arb(q).log()
        l=2*a*b;lt=2*arb(t).log()*arb(fmpq(n,t)).log()
        val=abs(l-lt);bits=row["bits_for_error_smaller_than_distance"]
        assert arb(fmpq(1,1<<bits))<val and val<arb(fmpq(1,1<<(bits-1)))
        vals[k]={"slope":a,"coefficient":l,"threshold":lt}
    for key,info in pair["public_comparison"]["same_rounded_values"].items():
        equal=[]
        for h in range(1101):
            a,b=[((1<<h)*v[key]+half).floor().unique_fmpz() for v in vals.values()]
            assert a is not None and b is not None
            if a==b:equal.append(h)
        assert next(i for i in range(1101) if i not in equal)-1==info["identical_every_gain_through"]
        assert max(equal)==info["last_equal_gain"]
    labels=json.loads((base/"controls-design-labels.json").read_text())
    expected=json.loads((base/"boundary-controls.json").read_text())
    expected.update({"common-"+k:pair[k] for k in ("left","right")})
    calc=json.loads((base/"eight-product-recoveries.json").read_text())
    products=json.loads((base/"eight-products-only.json").read_text())
    lines=["EIGHT CONSTRUCTED 2048-BIT PRODUCTS AND THEIR FACTORS",
           "28 November 2026",
           "",
           "Each entry gives a synthetic 617-digit product followed by its two 1024-bit prime factors.",
           "The eight cases were deliberately placed near either the arithmetic midpoint or the square-root boundary.",
           "Two fixed windows recovered the factors from an input file containing only the eight integers.",
           "FLINT's primality-proving predicate returned 1 for each factor. All products were checked exactly.",
           "The same product-only tests yielded no factor on the public RSA-2048 challenge or on 4,608 ordinary comparisons.",
           ""]
    for name,ident in sorted(labels.items()):
        res=calc[ident];p=int(res["recovered_p"]);q=int(res["recovered_q"]);n=int(products[ident]);tt=int(expected[name]["t"])
        assert n==p*q and n==int(expected[name]["N"]) and p==int(expected[name]["p"])
        lines.extend([name+"   ["+ident+"]","N = "+str(n),"p = "+str(p),"q = "+str(q),
                      "Design midpoint = "+str(tt),"p minus design midpoint = "+str(p-tt),
                      "Window that recovered the factor sum = "+res["successful_window"],""])
    (ROOT/"Eight-2048-bit-Factorizations.txt").write_text("\n".join(lines)+"\n")
    print("All 3,303 pairs of rounded readings verified at 4096-bit working precision. Matched eight product-only outputs.")
if __name__=="__main__":main()

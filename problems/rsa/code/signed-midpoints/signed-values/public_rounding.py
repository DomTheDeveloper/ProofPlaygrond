"""Certify coarse slope readings from the feasible interval alone, before scoring."""
from decimal import Decimal as Dec, getcontext, ROUND_FLOOR
from collections import Counter
from pathlib import Path
import json
from characters import at_zero

DATA=Path(__file__).resolve().parent/"data"


def main(cohort="holdout"):
    getcontext().prec=65
    # Decimal.ln is correctly rounded. This enlargement also covers the
    # elementary operations below throughout this cohort and these h values.
    guard=Dec("1e-49")
    prefix="" if cohort=="holdout" else cohort+"-"
    cases=json.loads((DATA/(cohort+"-products.json")).read_text())
    dmap=json.loads((DATA/(prefix+"public-twists.json")).read_text())["case_to_discriminant"]
    levels=(0,1,2,4,6,8,10,12,16)
    counts=Counter({h:0 for h in levels});outputs={}
    for key,raw in cases.items():
        n=int(raw);k=(n.bit_length()+1)//2;upper=(1<<k)-1
        lower=(n+upper-1)//upper
        c=at_zero(dmap[key])
        lowlog=Dec(lower).ln(); highlog=Dec(upper).ln()
        good={}
        for h in levels:
            mul=Dec((1<<(h+1))*c.numerator)/Dec(c.denominator)
            lo=int((mul*lowlog+Dec(".5")-guard).to_integral_value(rounding=ROUND_FLOOR))
            hi=int((mul*highlog+Dec(".5")+guard).to_integral_value(rounding=ROUND_FLOOR))
            if lo==hi:
                counts[h]+=1;good[str(h)]=str(lo)
        if good: outputs[key]=good
    out={"number_of_products":len(cases),"counts":counts,"certified_whole_number_readings":outputs}
    (DATA/(prefix+"public-rounded-slopes.json")).write_text(json.dumps(out,separators=(",",":"))+"\n")
    print("Certified rounded derivatives from N alone:",dict(counts))


if __name__=="__main__":
    import sys
    main(sys.argv[1] if len(sys.argv)>1 else "holdout")

"""Enclose the individual ordinary-zeta coefficient using only each balanced product."""
from decimal import Decimal as Dec, getcontext
from pathlib import Path
import json

DATA=Path(__file__).resolve().parent/"data"


def main(cohort="holdout"):
    getcontext().prec=85
    prefix="" if cohort=="holdout" else cohort+"-"
    cases=json.loads((DATA/(cohort+"-products.json")).read_text())
    epsilon=Dec(2)**-14
    # Decimal.ln is correctly rounded. Around ln(N)^2 < 2.1e6, 1e-70
    # exceeds the total rounding error of the following elementary operations.
    guard=Dec("1e-70"); rows={}
    for key,raw in cases.items():
        n=int(raw);k=(n.bit_length()+1)//2;upper=(1<<k)-1
        total=Dec(n).ln();gmax=2*Dec(upper).ln()-total
        hi=total*total/2+guard;lo=(total*total-gmax*gmax)/2-guard
        if (hi-lo)/2<=epsilon:
            rows[key]={"lower":str(lo),"upper":str(hi),"estimate":str((lo+hi)/2),
                       "maximum_absolute_error":str((hi-lo)/2)}
    out={"number_of_products":len(cases),"tolerance":str(epsilon),"certificates":rows}
    (DATA/(prefix+"public-coefficient.json")).write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out,indent=2))


if __name__=="__main__":
    import sys
    main(sys.argv[1] if len(sys.argv)>1 else "holdout")

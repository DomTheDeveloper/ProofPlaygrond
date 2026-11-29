"""Use disclosed factors to manufacture oracle readings for calibration only."""
from decimal import Decimal as Dec, getcontext, ROUND_HALF_EVEN
from pathlib import Path
import json
from characters import at_zero, jacobi
from dyadic import public_multiplier, signed_one

DATA=Path(__file__).resolve().parent/"data"
LEVELS=(0,2,4,6,8,10,12,14,16,18,20,24,1026)


def main(cohort="holdout"):
    getcontext().prec=395
    small_guard=Dec(10)**-67
    prefix="" if cohort=="holdout" else cohort+"-"
    cases=json.loads((DATA/(cohort+"-products.json")).read_text())
    answers=json.loads((DATA/(cohort+"-answers.json")).read_text())
    twists=json.loads((DATA/(prefix+"public-twists.json")).read_text())["case_to_discriminant"]
    f,levels,pads,beta,gain,amplitude=public_multiplier(1024)
    out={}
    for key,raw in cases.items():
        n=int(raw);p,q=map(int,answers[key])
        assert p*q==n and p>q
        d=twists[key]
        c=at_zero(d)
        r=p if jacobi(d,p)==1 else q
        assert jacobi(d,r)==1 and jacobi(d,n//r)==-1
        log_r=Dec(r).ln()
        base=2*Dec(c.numerator)/Dec(c.denominator)*log_r
        readings={}
        for h in LEVELS:
            value=base*Dec(1<<h)
            integer=int(value.to_integral_value(rounding=ROUND_HALF_EVEN))
            if Dec(".5")-abs(value-Dec(integer))<=small_guard:
                raise ArithmeticError("working precision insufficient to certify integer rounding")
            readings[str(h)]=str(integer)
        a=f.unit_power(p,levels);b=f.unit_power(q,levels)
        factors=f.multiply(signed_one(f,1 if p%4==1 else -1,a),
                           signed_one(f,1 if q%4==1 else -1,b))
        y=f.nearest(f.multiply(amplitude,factors))
        out[key]={"derivative_rounded":readings,"positive_value_rounded":str(y)}
    (DATA/(prefix+"calibrated-readings.json")).write_text(json.dumps(out,separators=(",",":"))+"\n")
    print("Synthesized from known factors",len(out),"sets of readings",flush=True)


if __name__=="__main__":
    import sys
    main(sys.argv[1] if len(sys.argv)>1 else "holdout")

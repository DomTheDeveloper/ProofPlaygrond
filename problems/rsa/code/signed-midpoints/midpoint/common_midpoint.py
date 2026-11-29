"""Construct two full-width examples on opposite sides of the same preselected arithmetic cut."""
from decimal import Decimal as Dec, localcontext
from math import gcd, isqrt, prod
from pathlib import Path
import json
from flint import fmpz
from joint_characters import prime_list, integer_cut

ROOT=Path(__file__).resolve().parent


def main():
    u=(1<<1024)-1
    t=15*(1<<1020)
    r=2*t-u
    low=(r-1)**2
    high=(r+1)**2-1
    wheel=prod(prime_list(181))
    out={}
    for side,step in (("left",-1),("right",1)):
        for e in range(1 if step==1 else 3,8000001,4):
            p=t+step*e
            assert p%4==1
            if gcd(p,wheel)!=1:continue
            qlo=(low+p-1)//p
            q=qlo+((3-qlo)%4)
            if q*p>high or gcd(q,wheel)!=1:continue
            if not fmpz(p).is_probable_prime() or not fmpz(q).is_probable_prime():continue
            n=p*q
            assert n.bit_length()==2048 and integer_cut(n)==t and p>q and n%4==3
            out[side]={"N":str(n),"p":str(p),"q":str(q),"t":str(t),"offset":p-t}
            break
        else:raise ArithmeticError("fixed window exhausted")
    with localcontext() as ctx:
        ctx.prec=450
        rows={}
        for sign,row in out.items():
            p,q,tv=(int(row[k]) for k in ("p","q","t"));n=p*q
            lp=Dec(p).ln();lc=2*lp*Dec(q).ln()
            cutoff=2*Dec(tv).ln()*(Dec(n)/tv).ln()
            rows[sign]={"slope":lp,"coefficient":lc,"threshold":cutoff}
        matches={}
        for key in rows["left"]:
            a,b=(s[key] for s in rows.values())
            same=[]
            for h in range(0,1101):
                scale=1<<h
                vals=[v*scale for v in (a,b)]
                assert all(Dec(".5")-abs(v-round(v))>Dec("1e-95") for v in vals)
                if round(vals[0])==round(vals[1]):same.append(h)
            different=next(h for h in range(1101) if h not in same)
            matches[key]={"identical_every_gain_through":different-1,"last_equal_gain":max(same),
                          "absolute_difference":str(abs(a-b))}
        for sign,row in rows.items():
            delta=abs(row["coefficient"]-row["threshold"])
            out[sign]["coefficient_distance_to_cutoff"]=str(delta)
            out[sign]["bits_for_error_smaller_than_distance"]=int((-delta.ln()/Dec(2).ln()).to_integral_value(rounding="ROUND_CEILING"))
    left,right=(int(y["N"]) for y in out.values())
    out["public_comparison"]={"common_high_bits":2048-(left^right).bit_length(),"different_bits":(left^right).bit_count(),
                              "same_rounded_values":matches}
    (ROOT/"results"/"common-midpoint.json").write_text(json.dumps(out,indent=2)+"\n")
    print("offsets",out["left"]["offset"],out["right"]["offset"],"common high bits",out["public_comparison"]["common_high_bits"],
          "matching precision",[(k,v["identical_every_gain_through"],v["last_equal_gain"]) for k,v in matches.items()])
if __name__=="__main__":main()

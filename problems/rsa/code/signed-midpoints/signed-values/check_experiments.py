"""Independent post-trial checks, including exact certified rounding of small readings."""
from collections import Counter
from decimal import Decimal as Dec, getcontext, ROUND_HALF_EVEN
from math import gcd, isqrt, prod
from pathlib import Path
import json
import mpmath as mp
from characters import at_zero, jacobi, primes_below, trial_midpoint
from dyadic import public_multiplier, decode_integer_value, signed_one
from audit_readings import midpoint_decision

DATA=Path(__file__).resolve().parent/"data"


def read(name):
    return json.loads((DATA/(name+".json")).read_text())


def main():
    mp.mp.dps=100;getcontext().prec=100
    new_inputs=read("small-inputs")
    original_answers=read("small-answers")
    named={"example-35":"35","example-143":"143","example-1073":"1073","example-1591":"1591"}
    inputs={**named,**new_inputs}
    all_small_primes={int(v) for pair in original_answers.values() for v in pair}
    divisors=primes_below(isqrt(max(all_small_primes))+1)
    for v in all_small_primes:
        for d in divisors:
            if d*d>v:break
            assert v%d, "composite generated small factor"
    gamma=read("gamma-blind")
    for key,data in gamma.items():
        n=int(inputs[key]);p=int(data["selected_factor"]);q=int(data["verified_other_factor"])
        assert n==p*q and jacobi(data["discriminant"],p)==1 and jacobi(data["discriminant"],q)==-1
        c=at_zero(data["discriminant"])
        assert abs(mp.mpf(data["slope"])-2*c.numerator*mp.log(p)/c.denominator) < mp.mpf("5e-7")
    runs={method:read(method+"-blind") for method in ("theta","grid","window")}
    direct={}
    for method,report in runs.items():
        for key,row in report.items():
            n=int(inputs[key]);a,b=row["values"]
            p,q=int(a["p"]),int(a["q"])
            assert p*q==n and (p,q)==(int(b["p"]),int(b["q"]))
            if key in original_answers:
                assert (p,q)==tuple(map(int,original_answers[key]))
            if key in direct:
                earlier=direct[key]["values"]
                for v,w in zip(earlier,row["values"]):
                    assert abs(mp.mpf(v["unamplified_L"])-mp.mpf(w["unamplified_L"]))<mp.mpf("1e-34")
            direct[key]=row
    padded={}
    for key,row in direct.items():
        n=int(inputs[key]);k=(n.bit_length()+1)//2
        if k<12:continue
        f,l,pads,_,gain,amp=public_multiplier(k)
        assert pads[-1]<(1<<(k-1)) and gcd(n,prod(pads))==1
        # The trial observable was generated directly from the period / theta sum.
        # Only its real value and the public padding are supplied to this decoder.
        spectral=mp.mpf(row["values"][1]["unamplified_L"])
        y=int(mp.nint(spectral*mp.mpf(sum(gain))/(2*f.one)))
        p,q,width=decode_integer_value(n,y,k)
        # After the integer product check, certify that the numerical experiment
        # really returned the correct nearest integer using exact dyadic enclosures.
        a=f.unit_power(p,l);b=f.unit_power(q,l)
        factors=f.multiply(signed_one(f,1 if p%4==1 else -1,a),signed_one(f,1 if q%4==1 else -1,b))
        assert f.nearest(f.multiply(amp,factors))==y
        padded[key]={"number_of_known_inert_primes":len(pads),"rounded_L":str(y),
                     "p":str(p),"q":str(q),"width_of_sum_certificate":width}
    full=read("holdout-products");answers=read("holdout-answers")
    dmap=read("public-twists")["case_to_discriminant"]
    public=read("public-rounded-slopes");scored=Counter();branch_from_public=Counter()
    for key,obs in public["certified_whole_number_readings"].items():
        n=int(full[key]);p,q=map(int,answers[key]);d=dmap[key]
        r=p if jacobi(d,p)==1 else q;c=at_zero(d)
        t=trial_midpoint(n);lt=Dec(t).ln();low=Dec(n).ln()-lt
        for hs,y in obs.items():
            h=int(hs);v=Dec(1<<(h+1))*Dec(c.numerator)*Dec(r).ln()/Dec(c.denominator)
            assert int(v.to_integral_value(rounding=ROUND_HALF_EVEN))==int(y)
            scored[hs]+=1
            branch_from_public[midpoint_decision(Dec(y),h,c,low,lt)]+=1
    assert list(branch_from_public)==["abstain"]
    records={}
    for key,rec in read("public-coefficient")["certificates"].items():
        p,q=map(int,answers[key]);truth=2*Dec(p).ln()*Dec(q).ln()
        assert Dec(rec["lower"])<=truth<=Dec(rec["upper"])
        records[key]={"truth_after_reveal":str(truth),"actual_absolute_error":str(abs(Dec(rec["estimate"])-truth))}
    summary={"new_inputs":len(new_inputs),"unique_new_prime_candidates_trial_division_verified":len(all_small_primes),
             "direct_gamma_products":len(gamma),"direct_theta_products":len(direct),
             "direct_theta_new_products":len(set(direct)&set(new_inputs)),
             "maximum_theta_bit_length":max(int(inputs[key]).bit_length() for key in direct),
             "direct_padded_reading_count":len(padded),"direct_padded_integer_readings":padded,
             "public_slope_rounding_verified":dict(scored),"public_first_decisions":dict(branch_from_public),
             "coefficient_postcheck":records}
    (DATA/"verification.json").write_text(json.dumps(summary,indent=2)+"\n")
    print({key:value for key,value in summary.items() if key!="direct_padded_integer_readings"})


if __name__=="__main__":
    main()

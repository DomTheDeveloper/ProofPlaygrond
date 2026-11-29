"""Decode provided measurements. The decoder reads no factor answer file."""
from collections import Counter
from decimal import Decimal as Dec, getcontext, ROUND_HALF_EVEN
from math import prod,log2
from pathlib import Path
import json
from characters import at_zero, trial_midpoint
from dyadic import public_multiplier, decode_integer_value

DATA=Path(__file__).resolve().parent/"data"
getcontext().prec=395


def midpoint_decision(integer,h,c,lower_log,upper_log):
    denominator=Dec(1<<(h+1))*Dec(c.numerator)/Dec(c.denominator)
    guard=Dec(10)**-300
    lo=(integer-Dec(".5"))/denominator-guard
    hi=(integer+Dec(".5"))/denominator+guard
    if lo>lower_log+guard and hi<upper_log-guard:
        return "left"
    if hi<lower_log-guard or lo>upper_log+guard:
        return "right"
    return "abstain"


def main(cohort="holdout"):
    prefix="" if cohort=="holdout" else cohort+"-"
    cases=json.loads((DATA/(cohort+"-products.json")).read_text())
    public=json.loads((DATA/(prefix+"public-twists.json")).read_text())
    measurements=json.loads((DATA/(prefix+"calibrated-readings.json")).read_text())
    f,levels,pads,beta,gain,amplitude=public_multiplier(1024)
    smooth=prod(pads)*4
    lengths=[];twisted_lengths=[];widths=[];branches={};outcomes={};selected=Counter()
    for key,raw in cases.items():
        n=int(raw); d=public["case_to_discriminant"][key];c=at_zero(d)
        obs=measurements[key]
        t=trial_midpoint(n); logt=Dec(t).ln(); lowerlog=Dec(n).ln()-logt
        p,q,width=decode_integer_value(n,int(obs["positive_value_rounded"]))
        side="left" if p<t else "right" if p>t else "equal"
        h=1026
        estimate=Dec(obs["derivative_rounded"][str(h)])*Dec(c.denominator)/(Dec(1<<(h+1))*Dec(c.numerator))
        rr=int(estimate.exp().to_integral_value(rounding=ROUND_HALF_EVEN))
        assert rr in (p,q) and n%rr==0
        selected["larger" if rr==p else "smaller"]+=1
        flags={}
        for hs,y in obs["derivative_rounded"].items():
            arrow=midpoint_decision(Dec(y),int(hs),c,lowerlog,logt)
            assert arrow=="abstain" or arrow==side
            branches.setdefault(hs,Counter())[arrow]+=1
            flags[hs]=arrow
        outcomes[key]={"decisions":flags,"central_sum_interval_width":width,"first_side":side}
        lengths.append((n*smooth).bit_length())
        twisted_lengths.append((n*int(public["character_details"][str(d)]["smooth_multiplier"],16)).bit_length())
        widths.append(width)
    from statistics import median
    report={"calibrated_inputs":len(cases),"positive_value_verified":len(cases),"slope_verified":len(cases),
            "slope_selected_factor":dict(selected),"first_midpoints_by_inert_prime_count":branches,
            "universal_padding":{"number_of_primes":len(pads),"last_prime":pads[-1],
              "product_bit_length":(smooth//4).bit_length(),"modulus_bit_lengths":[min(lengths),max(lengths)],
              "lower_log2_gain":log2(gain[0])-f.bits,"beta_approx":beta[0]/f.one,
              "median_sum_interval_width":median(widths),"max_sum_interval_width":max(widths)},
            "slope_modulus_bit_lengths":[min(twisted_lengths),max(twisted_lengths)]}
    (DATA/(prefix+"calibration-audit.json")).write_text(json.dumps(report,indent=2)+"\n")
    (DATA/(prefix+"calibration-directions.json")).write_text(json.dumps(outcomes,separators=(",",":"))+"\n")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    import sys
    main(sys.argv[1] if len(sys.argv)>1 else "holdout")

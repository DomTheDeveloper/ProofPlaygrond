"""Verify the all-input precision band and score it on the complete full-size cohort."""
from collections import Counter
import json
from pathlib import Path
import mpmath as mp
from dyadic import Fixed, beta

DATA=Path(__file__).resolve().parent/"data"


def main():
    # Keep enough working precision to subtract numbers differing in their 512th bit.
    mp.mp.dps=225
    fixed=Fixed(740)
    bi=beta(fixed,1)
    assert bi[0]*100000 > 66769*fixed.one and bi[1]*100000 < 66770*fixed.one
    B=mp.mpf(sum(bi))/(2*fixed.one)
    scale=mp.mpf(2)**512
    zmax=mp.log(2)/4
    shape_mid=(1+mp.cosh(zmax))/2
    cases=json.loads((DATA/"holdout-products.json").read_text())
    keys=json.loads((DATA/"holdout-answers.json").read_text())
    groups={}; counts=Counter(); magnitudes=[]; mixed=[]; error_known=[]
    for key,raw in cases.items():
        n=int(raw);p,q=map(int,keys[key]); assert p*q==n
        ep=1 if p%4==1 else -1
        eq=1 if q%4==1 else -1
        eta=ep*eq
        unpadded=B*(1-ep/mp.sqrt(p))*(1-eq/mp.sqrt(q))
        baseline=B*(1+eta/mp.sqrt(n))
        deviation=scale*(baseline-unpadded)
        assert abs(deviation)<2
        if eta==-1:
            counts["opposite"]+=1; mixed.append(float(abs(deviation)))
            assert abs(deviation)<mp.mpf(".5")
            continue
        label="both_1_mod_4" if ep==1 else "both_3_mod_4"
        counts[label]+=1
        assert (deviation>0)==(ep==1) and abs(deviation)>1
        magnitudes.append(float(abs(deviation)))
        estimate=baseline-ep*2*B/mp.root(n,4)*shape_mid
        error=scale*abs(unpadded-estimate)
        error_known.append(float(error));assert error < mp.mpf(1)/64
        groups.setdefault(n%4096,[]).append((n,ep,key,float(deviation)))
    pair=None
    for rows in groups.values():
        rows.sort()
        for left,right in zip(rows,rows[1:]):
            if left[1]==right[1]:continue
            distance=right[0]-left[0]
            if pair is None or distance<pair[0]:pair=(distance,left,right)
    dist,left,right=pair
    out={"beta_half_enclosure":["0.66769","0.66770"],"class_counts":dict(counts),
         "units":"absolute errors divided by 2^-512",
         "same_class_deviation_range":[min(magnitudes),max(magnitudes)],
         "max_mixed_class_deviation":max(mixed),"max_error_given_residuosity_bit":max(error_known),
         "nearest_opposite_example":{"same_residue_mod_4096":left[0]%4096,
            "normalized_product_separation":dist/2**2048,
            "cases":[{"case":x[2],"normalized_size":x[0]/2**2048,"scaled_baseline_minus_value":x[3]} for x in [left,right]]}}
    (DATA/"precision-band.json").write_text(json.dumps(out,indent=2)+"\n")
    print(json.dumps(out,indent=2))


if __name__=="__main__":
    main()

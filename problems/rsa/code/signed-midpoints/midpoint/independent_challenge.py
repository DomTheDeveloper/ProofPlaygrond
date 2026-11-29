"""Independent CRT cover of the two published challenge intervals using vectorized residue classes."""
from pathlib import Path
from flint import arb, ctx, fmpq
import json
import numpy as np
from joint_characters import characters,public_only,decode,prime_list

ROOT=Path(__file__).resolve().parent


def cover(n,begin,K,stop):
    mod=1;res=np.array([0],dtype=np.int64)
    primes=prime_list(stop)
    for m in (64,27,5,7,11,13,17,19):
        good=sorted({i for i in range(m) if any(((begin+i)**2-n-x*x)%m==0 for x in range(m))})
        inverse=pow(mod,-1,m)
        rm=res % m
        new=[res+mod*(((a-rm)*inverse)%m) for a in good]
        res=np.concatenate(new);mod*=m
    blocks=[]
    for base in range(0,K,mod):
        size=K-base
        blocks.append(base+res[res<size])
    candidates=np.concatenate(blocks)
    initial=len(candidates)
    for p in primes:
        if p<=19:continue
        # Euler criterion independently checks the existence of a square root.
        ok=np.array([pow(((begin+i)**2-n)%p,(p-1)//2,p) in (0,1) for i in range(p)],dtype=bool)
        candidates=candidates[ok[candidates%p]]
        if not candidates.size:break
    assert candidates.size==0
    return {"coarse_modulus":mod,"survivors_after_19":initial,"survivors_at_reported_prime":0}


def main():
    a=json.loads((ROOT/"results"/"rsa2048-bounds.json").read_text());n=int(a["N"])
    checks={}
    for k,row in a["public_interval_checks"].items():
        checks[k]=cover(n,int(row["start_half_sum"]),int(row["positions"]),row["largest_odd_prime"])
    slopes=public_only(n,characters(2048));decs,conflict=decode(n,slopes,(2048,))
    assert decs[2048]==("open","open",False)
    checks["certified_rounded_L_derivatives_from_public_size"]=len(slopes)
    checks["ordinary_direction_from_those_derivatives"]="unresolved"
    checks["example_derivatives"]=[{"D":c.d,"nearest_integer":y} for c,y in slopes[:6]]
    # For D=-3 the multiplier 2L(0,chi_D) is 2/3. Bound the marked prime by N/U and U.
    assert [(c.d,y) for c,y in slopes] == [(-3,473)]
    ctx.prec=192
    upper_factor=(1<<1024)-1
    multiplier=arb(fmpq(2,3))
    lower=multiplier*(arb(n).log()-arb(upper_factor).log())
    upper=multiplier*arb(upper_factor).log()
    outer_low=fmpq(47302253,100000)
    outer_high=fmpq(47318848,100000)
    assert arb(outer_low)<lower and upper<arb(outer_high)
    checks["D_minus_3_slope_outer_interval_given_equal_width"]=["473.02253","473.18848"]
    (ROOT/"results"/"challenge-independent-check.json").write_text(json.dumps(checks,indent=2)+"\n")
    print(checks)
if __name__=="__main__":main()

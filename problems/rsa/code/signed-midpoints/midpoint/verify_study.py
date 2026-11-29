"""Independently verify comparisons, exact products, local lifts and calibrated certificates."""
from collections import Counter
from functools import lru_cache
from math import gcd,isqrt,prod
from pathlib import Path
import json
from flint import fmpz,fmpq,arb,ctx

ROOT=Path(__file__).resolve().parent
ctx.prec=320


def load(name):
    return json.loads((ROOT/name).read_text())


def primes(n):
    return [x for x in range(2,n+1) if all(x%y for y in range(2,isqrt(x)+1))]


def symbol(d,a):
    # Kronecker (d/a) for positive a, independently using FLINT's Jacobi.
    if a==0:return 0
    e=(a&-a).bit_length()-1
    if e and d%2==0:return 0
    b=a>>e
    return (-1 if e%2 and d%8 in (3,5) else 1)*int(fmpz(d).jacobi(b))


@lru_cache(maxsize=16000)
def mu(d):
    m=-d
    return fmpq(-2*sum(i*symbol(d,i) for i in range(1,m+1)),m)


def check_adaptive(n,p,q,observations,t,how,truth):
    lt=arb(t).log();lq=arb(n).log()-lt;half=arb(fmpq(1,2))
    qp=[arb(p).log(),arb(q).log()]
    neg=0;disc_product=1
    for d,y in observations:
        s=int(fmpz(d).jacobi(p));other=int(fmpz(d).jacobi(q))
        assert s*other==-1
        a=arb(mu(d));actual=int((a*qp[s<0]+half).floor().unique_fmpz())
        assert actual==y
        lo=(arb(y)-half)/a;hi=(arb(y)+half)/a
        if how=="single":
            assert len(observations)==1
            if truth=="left":
                assert lq<lo and hi<lt
            else:
                assert hi<lq or lo>lt
        else:
            pos=(lo<lt and lt<hi);minus=(lo<lq and lq<hi)
            assert bool(pos)!=bool(minus)
            neg+=int(bool(minus));disc_product*=d
    if how=="joint":
        assert truth=="left" and neg%2 and disc_product>0 and isqrt(disc_product)**2==disc_product


def locally_square(D,ell):
    if D==0:return True
    if D<0:raise ValueError("this study uses real admissible traces")
    if ell==2:
        v=(D&-D).bit_length()-1
        return not v%2 and (D>>v)%8==1
    while D%ell==0:
        D//=ell
        if D%ell:return False
        D//=ell
    return pow(D%ell,(ell-1)//2,ell)==1


def verify_finite_densities():
    # Direct finite trace-image enumeration. Bounding the missing singular
    # neighborhoods gives a conservative O(1/modulus) convergence check here.
    worst=0;checked=0
    for ell,maxe in [(2,14),(3,9),(5,6),(7,5),(11,4),(13,4),(17,3)]:
        mod=ell**maxe
        for n in ([1,3,5,7,9,11,13,15] if ell==2 else list(range(1,ell))):
            image={(x+n*pow(x,-1,mod))%mod for x in range(1,mod) if x%ell}
            if ell==2:den={1:(1,48),3:(1,8),5:(1,16),7:(1,8)}[n%8]
            elif pow(n,(ell-1)//2,ell)==ell-1:den=(ell-1,2*ell)
            else:den=(ell*ell-2*ell-1,2*ell*(ell+1))
            extra=fmpq(len(image))-fmpq(mod*den[0],den[1])
            assert 0<=extra<=4,(ell,n,str(extra))
            worst=max(worst,float(extra));checked+=1
    return {"finite_image_comparisons":checked,"maximum_excess_in_residue_classes":worst}


def main():
    nums=load("cohort-public.json");ans=load("cohort-answers.json")
    arcs=load("results/public-cases.json")
    certs=load("results/adaptive-cases.json");mid=load("results/midpoint-margin-cases.json")
    diag=load("results/diagonal-cases.json")
    pp=primes(719);totchars=0
    for key,raw in nums.items():
        n=int(raw);p,q=map(int,ans[key]);r=isqrt(n);U=(1<<1024)-1
        t=(r+1+U)//2;g=r+isqrt(U-r);truth="left" if p<t else "right" if p>t else "equal"
        assert p*q==n and p>q and p.bit_length()==q.bit_length()==1024
        assert p>int(diag[key]["proven_right_of"])>=g
        assert abs(p-t)>=int(mid[key]["certified_min_abs_p_minus_t"])
        assert certs[key]["direction"]==truth
        obs=certs[key]["certificate"];totchars+=len(obs)
        check_adaptive(n,p,q,obs,t,certs[key]["first_certificate_type"],truth)
        row=arcs[key]
        for j,ss in enumerate(row["ordinary_examples"]+[row["geo_second_example"]]):
            s=int(ss);D=s*s-4*n
            assert s%2==0 and D>0
            if j==0:assert (t*s<t*t+n and s*s>4*n)
            if j==1:assert (t*s>t*t+n and U*s<=U*U+n)
            if j==2:
                ad=r+isqrt((g-r+1)*(U-r))
                assert g*s>g*g+n and ad*s<ad*ad+n
            for ell in pp:
                if j==2 and ell>359:break
                assert locally_square(D,ell)
    proven=load("results/prime-proofs.json");designs=load("results/boundary-controls.json")
    related=load("results/common-midpoint.json");found=load("results/midpoint-margin.json")["designed_controls"]
    for name in ("left","right"):
        designs["common-"+name]=related[name]
    checked=set()
    for kk,rr in designs.items():
        n,p,q=(int(rr[k]) for k in ("N","p","q"))
        assert p>q and p*q==n and n.bit_length()==2048
        if kk in found:
            f=found[kk]["factorization"];assert (p,q)==(int(f["p"]),int(f["q"]))
        checked.update((p,q))
    pairs=0
    for f in (ROOT/"results").glob("bit-*.json"):
        pair=json.loads(f.read_text());n0,n1=(int(pair[s]["N"]) for s in ("left","right"))
        assert n0^n1==1<<pair["bit"]
        for k in ("left","right"):
            row=pair[k];n,p,q=(int(row[v]) for v in ("N","p","q"))
            t=(isqrt(n)+(1<<1024))//2
            assert p*q==n and p>q and p.bit_length()==q.bit_length()==1024 and n.bit_length()==2048
            assert (p<t if k=="left" else p>t)
            checked.update((p,q))
        pairs+=1
    assert all(proven[str(x)]["flint_is_prime"]==1 for x in checked)
    curves=verify_finite_densities()
    out={"cohort_input_count":len(nums),"adaptive_certificate_observations_checked_with_Arb":totchars,
         "independently_checked_adaptive_decisions":len(certs),"local_witnesses_checked":3*len(nums),
         "known_factor_lower_bounds_and_midpoint_gaps_checked":len(nums),"bit_flip_pairs":pairs,
         "constructed_factor_candidates_with_proof_records":len(checked),"density_checks":curves}
    (ROOT/"results"/"verification.json").write_text(json.dumps(out,indent=2)+"\n");print(out)
if __name__=="__main__":main()

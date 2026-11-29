"""Verify product identities, branch labels, the fitted curves, and portable primality certificates."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import gcd,isqrt,log2
from pathlib import Path

from affine_products import index_roots, reconstruct, val2
from dyadic_search import approximants,progressions
from excluded_suffixes import excluded_suffixes
from lift import domain,recover,threshold
from ratio_search import all_weight_pairs,covered,slopes

HERE=Path(__file__).resolve().parent


def read(name):
    return json.loads((HERE/name).read_text())


def prime_from_chain(proof):
    return proof if isinstance(proof,int) else proof[0][0]


def branch(n,p):
    lo,hi,_,_=domain(n)
    path=""
    for _ in range(4):
        m=(lo+hi)//2
        if p<=m:
            path+="L";hi=m
        else:
            path+="R";lo=m+1
    return path


def audit(certify=True):
    public={r["id"]:r["n"] for r in read("mixed-inputs.json")}
    n_target=int(read("number-15.json")["n"])
    i_target=next(i for i,n in public.items() if n==n_target)
    cohorts=read("cohorts.json")
    reference={}
    if certify:
        from cypari import pari
        pari.allocatemem(128<<20,1<<30,silent=True)
    for i,n in public.items():
        assert sha256(str(n).encode()).hexdigest()[:14]==i and n.bit_length()==2048
        if i==i_target:continue
        chains=read("certificates/"+i+".json")
        p,q=(prime_from_chain(chains[k]) for k in ("p","q"))
        assert p*q==n and p>q and p.bit_length()==q.bit_length()==1024
        reference[i]=(p,q)
        if cohorts[i]["kind"]=="earlier-four-cuts":assert branch(n,p)==cohorts[i]["label"]
        if certify:
            for cert in chains.values():assert int(pari(str(cert)).primecertisvalid())==1

    recovered={}
    separate=set()
    ratio_set=set()
    dyadic_set=set()
    curve_set=set()
    for i,n in public.items():
        r=read("ratio-results/"+i+".json")
        hit=r["answer"]
        if hit:
            p,q=hit["p"],hit["q"]
            A,B,k,off=(hit[x] for x in ("A","B","k","offset"))
            assert A==1+isqrt(k*n-1)+off and 0<=off<r["width"] and A*A-B*B==k*n
            assert {p,q}=={gcd(n,A+B),gcd(n,A-B)}
            assert (p,q)==reference[i]
            recovered[i]=[p,q];ratio_set.add(i);separate.add(i)
        else:
            assert r["visited"]==r["distinct_multipliers"]
            dr=read("dyadic-results/"+i+".json")
            assert dr["records"]==[list(z) for z in approximants(n,dr["height"])]
            for run in dr["runs"]:
                u,v=run["u"],run["v"]
                j,lanes=progressions(n,u,v,dr["cap"])
                assert j==run["j"] and sum(t[1] for t in lanes)==run["candidates"]
                assert len(run["lanes"])==len(lanes)
                for lane,(start,size,step,e) in zip(run["lanes"],lanes):
                    assert (lane["first"],lane["count"])==(start,size)
                    for t in lane["squares"]:
                        assert 0<=t<size
                        D=(start+t*step)**2-u*v*n
                        assert isqrt(D)**2==D
            if dr["answer"]:
                assert tuple(dr["answer"])==reference[i]
                recovered[i]=dr["answer"];dyadic_set.add(i);separate.add(i)
    fitted=read("mixed-affine-results.json")
    triplets=set()
    for r in fitted["relations"]:
        a,b,c,s=(r[k] for k in ("a","b","c","disc_sqrt"))
        assert a and s*s==b*b-4*a*c
        anchor=r["anchors"]
        xs=r["coordinates"]
        ns=[public[i] for i in anchor]
        assert c==ns[0] and all(a*x*x+b*x+c==n for x,n in zip(xs,ns))
        d1,d2=ns[1]-c,ns[2]-c
        power=r["removed_power"]
        bits=r["reconstruction_bits"]
        assert power==min(val2(d1),val2(d2))
        modulus=1<<bits
        assert reconstruct((d2>>power)*pow(d1>>power,-1,modulus),bits)==(xs[2],xs[1])
        assert len(set(anchor))==3 and tuple(sorted(anchor)) not in triplets
        triplets.add(tuple(sorted(anchor)))
        for i,hits in r["all_members"].items():
            n=public[i]
            roots=set(index_roots(a,b,c,n))
            for hit in hits:
                t=Fraction(hit["t"]);p=hit["p"];q=hit["q"]
                assert t in roots and (p,q)==reference[i]
                g={(gcd(n,(2*a*t+b+z).numerator)) for z in (s,-s)}
                assert p in g or q in g
                curve_set.add(i);recovered[i]=[p,q]
        obs=r["target_membership"]
        ell=obs["prime"];v=(b*b+4*a*(n_target-c))%ell
        assert obs["kind"]=="quadratic_nonresidue" and obs["residue"]==v
        assert all(ell%d for d in range(2,isqrt(ell)+1)) and v not in {z*z%ell for z in range(ell)}
    assert len(triplets)==8 and len(separate)==20 and len(recovered)==24
    assert set(fitted["recovered_ids"])==curve_set and len(curve_set)==8
    residue=read("residue-transfer.json")
    training=residue["training"]
    common=0
    for i in training[1:]:
        for a,b in zip(reference[i],reference[training[0]]):
            common=gcd(common,abs(a-b))
    assert common==residue["K"] and residue["a"]==reference[training[0]][0]%common
    phits={i for i,r in residue["predictions"].items() if r["answer"]}
    assert phits==ratio_set-set(training)
    for i in phits:
        r=residue["predictions"][i]
        p,q=r["answer"]
        u,v,A,B,G=r["witness"]
        assert (p,q)==reference[i] and p%common==residue["a"]
        assert 2*A==u*p+v*q and B*B==A*A-u*v*public[i] and G==gcd(common,u*residue["a"]**2-v*public[i])
    lifts=read("lift-transfers.json")
    for row in lifts["transfers"]:
        i=row["held_out"];anchor_p=reference[row["anchor"]][0]
        assert i!=row["anchor"]
        assert row["holdout_fit"]==recover(public[i],1<<row["bits"],anchor_p)
        assert tuple(row["holdout_fit"]["answer"])==reference[i]
        assert row["target_fit"]==recover(n_target,1<<threshold(n_target),anchor_p)
        assert row["target_fit"]["answer"] is None
    tr=read("ratio-results/"+i_target+".json")
    dr=read("dyadic-results/"+i_target+".json")
    target_slopes=slopes(n_target,384)
    multipliers=list(dict.fromkeys(u*v for u,v in target_slopes))
    assert tr["coverage"]==covered(n_target,target_slopes,1<<33)
    full_coverage=covered(n_target,all_weight_pairs(multipliers),1<<33)
    replay=read("real-replay.json")
    replay_rows=replay["by_multiplier"]
    assert [row[0] for row in replay_rows]==multipliers
    assert all(not row[3] for row in replay_rows)
    assert replay["summary"]["width"]==tr["width"]
    assert replay["summary"]["total_levels"]==tr["visited"]*tr["width"]
    assert not dr["answer"] and len(dr["runs"])==len(dr["records"])
    assert {(run["u"],run["v"]) for run in dr["runs"]}==set(map(tuple,dr["records"]))
    assert not any(lane["squares"] for r in dr["runs"] for lane in r["lanes"])
    suffixes=excluded_suffixes(n_target,dr["runs"])
    assert suffixes==read("target-excluded-suffixes.json")
    for a in map(int,suffixes["residues"]):
        assert any((r["u"]*a*a-r["v"]*n_target)%(1<<r["j"])==0 for r in dr["runs"])
    assert not residue["target_deeper"]["answer"]
    deep=residue["target_deeper"]
    symmetries=read("target-symmetries.json")["trained_small"]
    assert len(symmetries)==4 and all(job["answer"] is None for job in symmetries.values())
    assert symmetries["larger"]["positions"]==deep["positions"]
    L,U,_,_=domain(n_target)
    controls=Counter(cohorts[i]["kind"] for i in recovered)
    evidence=dict(known_products=len(reference),public_products=len(public),
        prime_certificates=(2*len(reference) if certify else 0),
        single_product_recoveries=len(separate),affine_recoveries=len(curve_set),
        unique_recoveries=len(recovered),recoveries_by_cohort=dict(controls),unknown_target=i_target,
        actual_target_first_direction=None,target_coverage_log2=log2(tr["coverage"]["candidates"]),
        target_coverage_fraction_log2=log2(tr["coverage"]["candidates"])-log2(U-L+1),
        target_unconditional_real_candidates=tr["coverage"]["candidates"],
        target_all_weight_intervals=full_coverage["distinct_intervals"],
        target_all_weight_candidates=full_coverage["candidates"],
        target_all_weight_fraction_log2=log2(full_coverage["candidates"])-log2(U-L+1),
        target_value_square_levels=tr["visited"]*tr["width"],
        target_valuation_records=len(dr["runs"]),target_valuation_levels=sum(r["candidates"] for r in dr["runs"]),
        target_suffix_bits=suffixes["bits"],target_excluded_suffixes=suffixes["excluded_count"],
        target_deeper_hypothesis_slopes=deep["visited"],target_deeper_hypothesis_positions=deep["positions"],
        training_ids=training,trained_modulus=common,trained_residue=residue["a"],
        inferred_holdouts=len(phits),inferred_square_tests=sum(residue["predictions"][i]["positions"] for i in phits),
        affine_triples_tested=fitted["triples"],affine_splitting_triples=len(triplets))
    return evidence,[dict(id=i,cohort=cohorts[i]["kind"],N=str(public[i]),p=str(pair[0]),q=str(pair[1]),
         first_four_directions=branch(public[i],pair[0]),
         methods=[name for name,pool in (("single-product rational ratio",ratio_set),("single-product power of two",dyadic_set),
                   ("related-product interpolation",curve_set)) if i in pool]) for i,pair in sorted(recovered.items())]

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--skip-prime-proofs",action="store_true");ap.add_argument("--save",action="store_true")
    args=ap.parse_args();data,results=audit(not args.skip_prime_proofs)
    if args.save:
        (HERE/"summary.json").write_text(json.dumps(data,indent=2)+"\n")
        (HERE/"recovered-factors.json").write_text(json.dumps(dict(count=len(results),products=results),indent=2)+"\n")
    print(json.dumps(data,indent=2))

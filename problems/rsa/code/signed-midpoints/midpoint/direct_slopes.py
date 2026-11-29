"""Evaluate marked derivatives by rigorously bounded real log-gamma sums on small integers."""
from functools import lru_cache
from math import gcd
from pathlib import Path
import json, time
from flint import arb, fmpq, ctx
from joint_characters import characters, decode, integer_cut, prime_list

ROOT=Path(__file__).resolve().parent
ctx.prec=128


@lru_cache
def base(d):
    ch=next(c for c in characters(256) if c.d==d)
    order=-d
    summ=arb(0)
    for b in range(1,order+1):
        s=ch.table[b%order]
        if s:summ+=s*arb(fmpq(b,order)).lgamma()
    c0=-fmpq(sum(b*s for b,s in enumerate(ch.table)),order)
    return c0,summ


def slope(n,ch,nonunits):
    d=-ch.d
    c0,primitive=base(ch.d)
    total=arb(c0)*arb(n).log()+primitive
    M=d*n;cost=0
    for j in range(d):
        off=j*n
        for b in nonunits:
            a=off+b
            s=ch.table[a%d]
            if s:
                total-=s*arb(fmpq(a,M)).lgamma()
                cost+=1
    integer=(total+arb(fmpq(1,2))).floor().unique_fmpz()
    if integer is None:raise ArithmeticError("ambiguous certified integer")
    return total,int(integer),cost


def independent(n,ch):
    d=-ch.d;M=d*n;val=arb(0)
    for a in range(1,M+1):
        s=ch.table[a%d]
        if s and gcd(a,n)==1:val+=s*arb(fmpq(a,M)).lgamma()
    return val


def design():
    ps=[p for p in prime_list(63) if p>=32]
    cases={str(p*q):32 for p in ps for q in ps if q<p and (p*q).bit_length()==12}
    # These additional illustrative products were selected for a failed individual comparison.
    # The numerical evaluation receives only N and the conductors named in the certificate.
    extra=json.loads((ROOT/"results"/"toy-joint-cases.json").read_text())
    return cases,{row["N"]:[x["D"] for x in row["conflict"]] for row in extra}


def main():
    cases,extra=design();data={};stats={"full_family_inputs":0,"single_decisions":0,"joint_decisions":0,
                                        "joint_only":0,"extra_examples":0,"numerical_readings":0}
    all_chars=characters(256)
    for n in sorted(set(map(int,cases))|set(extra)):
        full=str(n) in cases
        selected=[ch for ch in all_chars if ch.table[n%-ch.d]==-1 and
                  ((full and -ch.d<=32) or ch.d in extra.get(n,[]))]
        positions=[a for a in range(1,n+1) if gcd(a,n)>1]
        values=[]
        records=[]
        for ch in selected:
            start=time.monotonic();v,y,cost=slope(n,ch,positions)
            if n==2279 and ch.d in extra[n]:
                original=independent(n,ch)
                assert v.overlaps(original) and (original+arb(fmpq(1,2))).floor().unique_fmpz()==y
            values.append((ch,y))
            records.append({"D":ch.d,"rounded":y,"interval":str(v),"nonunit_gamma_terms":cost,
                            "seconds":round(time.monotonic()-start,5)})
        results,conf=decode(n,values,(256,))
        single,joint,con=results[256]
        if full:
            stats["full_family_inputs"]+=1
            stats["single_decisions"]+=single!="open"
            stats["joint_decisions"]+=joint!="open"
            stats["joint_only"]+=single=="open" and joint!="open"
        else:stats["extra_examples"]+=1
        stats["numerical_readings"]+=len(values)
        data[str(n)]={"original_midpoint":integer_cut(n),"complete_family_up_to_32":full,
                      "individual":single,"joint":joint,"dependency":conf,"derivatives":records}
    out={"scope":"all full-width six-bit prime pairs, plus separately selected examples","counts":stats,"records":data}
    (ROOT/"results"/"direct-toys.json").write_text(json.dumps(out,indent=2)+"\n")
    print(stats)
    for n in extra:
        print(n,data[str(n)]["individual"],data[str(n)]["joint"],len(data[str(n)]["derivatives"]))
if __name__=="__main__":main()

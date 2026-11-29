"""Combine nearest-integer marked slopes in a quadratic-character consistency test."""
from dataclasses import dataclass
from decimal import Decimal as Dec, getcontext
from functools import lru_cache
from math import isqrt
from pathlib import Path
from collections import Counter
import argparse
import json

ROOT = Path(__file__).resolve().parent
getcontext().prec = 78
HALF = Dec("0.5")
GUARD = Dec("1e-66")
CUTS = (32, 64, 128, 256, 512, 1024, 2048)


def prime_list(limit):
    return [x for x in range(2, limit+1) if all(x % y for y in range(2, isqrt(x)+1))]


def character_value(d, a):
    if a == 0:
        return 0
    sign = 1
    while a % 2 == 0:
        if d % 2 == 0:
            return 0
        if d % 8 in (3,5):
            sign = -sign
        a //= 2
    d %= a
    while d:
        while d % 2 == 0:
            d //= 2
            if a % 8 in (3,5):
                sign = -sign
        if a % 4 == d % 4 == 3:
            sign = -sign
        d, a = a % d, d
    return sign if a == 1 else 0


@dataclass(frozen=True)
class Character:
    d: int
    vector: int
    table: tuple
    multiplier: Dec


@lru_cache(maxsize=4)
def characters(bound):
    ps = prime_list(bound)
    result = []
    for m in range(3, bound+1):
        d = -m
        if d % 4 == 1:
            fundamental = d
        elif d % 4 == 0 and (d//4) % 4 in (2,3):
            fundamental = d//4
        else:
            continue
        if any(fundamental % (l*l) == 0 for l in ps if l*l <= abs(fundamental)):
            continue
        v = 1 # The sign -1, followed by one coordinate per rational prime.
        for i, l in enumerate(ps):
            if l > abs(fundamental):
                break
            if fundamental % l == 0:
                v |= 1 << (i+1)
        vals = tuple(character_value(d,a) for a in range(m))
        num = -2*sum(a*c for a,c in enumerate(vals))
        assert num > 0
        result.append(Character(d,v,vals,Dec(num)/m))
    return tuple(result)


def integer_cut(n):
    u = (1 << ((n.bit_length()+1)//2))-1
    return (isqrt(n)+1+u)//2


def add_equation(basis, vector, signbit, ids):
    # A provenance bitset accompanies the row operations, yielding an explicit
    # inconsistent dependency if reduction reaches 0 = 1.
    while vector:
        i = vector.bit_length()-1
        if i not in basis:
            basis[i] = vector,signbit,ids
            return 0
        v,s,k = basis[i]
        vector ^= v
        signbit ^= s
        ids ^= k
    return ids if signbit else 0


def signed_comparison(multiplier, value, lmid, delta):
    """Use conservative intervals. 'forced' applies to every x >= delta."""
    centered = Dec(value) - multiplier*lmid
    x = multiplier*delta
    radius = HALF+GUARD
    if x > abs(centered)+radius:
        return "left",None
    if x+radius < abs(centered):
        return "right",None
    plus = abs(x-centered) <= radius
    minus = abs(-x-centered) <= radius
    if plus == minus:
        return None,None
    return None,0 if plus else 1


def decode(n, observations, limits=CUTS):
    t = integer_cut(n)
    lmid = Dec(n).ln()/2
    delta = Dec(t).ln()-lmid
    individual = set()
    forced = []
    basis = {}
    contradiction = 0
    first_conflict = None
    j = 0
    out = {}
    cached = {}
    for limit in limits:
        while j < len(observations) and -observations[j][0].d <= limit:
            ch, y = observations[j]
            key = (ch.multiplier,y)
            if key not in cached:
                cached[key] = signed_comparison(ch.multiplier,y,lmid,delta)
            branch, signbit = cached[key]
            if branch:
                individual.add(branch)
            if signbit is not None and not contradiction:
                i=len(forced)
                forced.append((ch,y,signbit))
                contradiction=add_equation(basis,ch.vector,signbit,1<<i)
                if contradiction:
                    first_conflict=[{"D":rec.d,"y":val,"required_sign":1 if b==0 else -1}
                                    for i,(rec,val,b) in enumerate(forced) if (contradiction>>i)&1]
            j += 1
        assert len(individual) <= 1
        if contradiction:
            assert "right" not in individual
        only=next(iter(individual),"open")
        out[limit] = (only, "left" if contradiction else only, bool(contradiction))
    return out,first_conflict


def read(name):
    return json.loads((ROOT/name).read_text())


def synthesize(n, p, q, chars):
    assert p > q and n == p*q
    logs = (Dec(p).ln(), Dec(q).ln())
    ycache = {}
    result=[]
    for ch in chars:
        m = -ch.d
        if ch.table[n%m] != -1:
            continue
        i = 0 if ch.table[p%m] == 1 else 1
        key = (ch.multiplier,i)
        if key not in ycache:
            val=ch.multiplier*logs[i]; y=round(val)
            assert abs(val-y) < HALF-GUARD
            ycache[key] = y
        result.append((ch,ycache[key]))
    return result


def public_only(n,chars):
    u=(1<<((n.bit_length()+1)//2))-1
    # Both t and N/t lie inside the same enclosing interval for either marked prime.
    hi=Dec(u).ln()
    lo=Dec(n).ln()-hi
    good={}
    out=[]
    for ch in chars:
        if ch.table[n%-ch.d] != -1: continue
        f=ch.multiplier
        if f not in good:
            a=f*lo-GUARD;b=f*hi+GUARD
            good[f]=round(a) if round(a)==round(b) else None
        if good[f] is not None:
            out.append((ch,good[f]))
    return out


def analyze_toys(chars):
    ps=prime_list(256)
    rows=[]
    for i,p in enumerate(ps):
        for q in ps[:i]:
            n=p*q
            if q<17 or p.bit_length()!=q.bit_length() or n.bit_length()!=2*p.bit_length():
                continue
            observations=synthesize(n,p,q,chars)
            result,conf=decode(n,observations)
            if not conf: continue
            early=next((h for h,(single,joint,conflict) in result.items()
                        if single=="open" and joint=="left"),None)
            if early is None:continue
            rows.append({"N":n,"p":p,"q":q,"t":integer_cut(n),"family":early,"conflict":conf})
    rows.sort(key=lambda row:(max(-i["D"] for i in row["conflict"])*row["N"],len(row["conflict"])))
    (ROOT/"results"/"toy-joint-cases.json").write_text(json.dumps(rows,indent=2)+"\n")
    print("toy cases with extra joint decision",len(rows), "first",rows[:1],flush=True)


def analyze_full(chars):
    ns=read("cohort-public.json")
    ans=read("cohort-answers.json")
    summary={g:{str(h):Counter() for h in CUTS} for g in ("holdout","confirm")}
    paper_cases=[]
    public_count=Counter()
    rows={}
    for name,raw in ns.items():
        n=int(raw);p,q=map(int,ans[name]);cohort=name.split("-")[0]
        values=synthesize(n,p,q,chars)
        decoded,conflict=decode(n, values)
        t=integer_cut(n)
        truth="right" if p>t else "left" if p<t else "equal"
        for h,(single,joint,conf) in decoded.items():
            c=summary[cohort][str(h)]
            c["total"]+=1
            c["single_"+single]+=1
            c["joint_"+joint]+=1
            c["contradiction_among_ambiguous"]+=conf
            c["joint_only_decisions"]+=single=="open" and joint!="open"
            assert single in ("open",truth) and joint in ("open",truth)
        early=next((h for h,(i,j,c) in decoded.items() if i=="open" and j!="open"),None)
        if early is not None and len(paper_cases)<30:
            paper_cases.append({"case":name,"max_abs_D":early,"direction":truth,"conflict":conflict})
        pub=public_only(n,chars)
        public_count["known_readings"]+=len(pub)
        public_count["inputs_with_any"]+=int(bool(pub))
        pd,pc=decode(n,pub,(2048,))
        assert pd[2048]==("open","open",False) and pc is None
        rows[name]={"truth":truth,"public_count":len(pub),
                    "first_joint_only_family":early,"first_conflict":conflict,
                    "decisions":{str(h):list(keys) for h,keys in decoded.items()}}
    out={"sources":"rounded observations synthesized from disclosed factors",
         "family_sizes":{str(h):sum(-ch.d<=h for ch in chars) for h in CUTS},
         "by_cohort":summary,"public_only":public_count,"illustrations":paper_cases}
    (ROOT/"results"/"joint-summary.json").write_text(json.dumps(out,indent=2)+"\n")
    (ROOT/"results"/"joint-cases.json").write_text(json.dumps(rows,separators=(",",":"))+"\n")
    for group,vals in summary.items():
        print(group,[(h,cs["single_left"]+cs["single_right"],cs["joint_only_decisions"],cs["contradiction_among_ambiguous"]) for h,cs in vals.items()],flush=True)
    print("public",public_count,flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study",choices=["toys","cohorts"])
    args=parser.parse_args();chars=characters(max(CUTS))
    analyze_toys(chars) if args.study=="toys" else analyze_full(chars)

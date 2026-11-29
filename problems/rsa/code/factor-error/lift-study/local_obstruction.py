"""All-powers local survivors in both factor-sum halves for the fixed example."""
import json
from math import isqrt
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'sum-study'))
from sum_search import balanced_domain


def primes_through(n):
    return [p for p in range(2,n+1) if all(p%k for k in range(2,isqrt(p)+1))]


def stable_classes(n,p):
    # Each selected class fixes an even square valuation and a square unit.
    if p==2:
        m=128
        allowed=[h for h in range(m) if any((h*h-n)%(8*4**j)==4**j for j in (0,1,2))]
    elif p==3:
        m=27
        allowed=[h for h in range(m) if (h*h-n)%3==1 or (h*h-n)%27==9]
    else:
        m=p
        sq={x*x%p for x in range(1,p)}
        allowed=[h for h in range(p) if (h*h-n)%p in sq]
        regular=(p-2-(1 if pow(n,(p-1)//2,p)==1 else -1))//2
        assert len(allowed)==regular
    assert allowed
    while m%p==0:
        step=m//p
        reduced=sorted({h%step for h in allowed})
        if len(reduced)*p!=len(allowed): break
        m,allowed=step,reduced
    return m,allowed


def valuation_condition(d,p):
    # Independent exact criterion for a nonzero integer to be a p-adic square.
    if d==0: return True
    val=0
    while d%p==0:
        val+=1
        d//=p
    return val%2==0 and (d%8==1 if p==2 else pow(d%p,(p-1)//2,p)==1)


def study(n):
    start,end,split=balanced_domain(n,1024)
    halves=((start,split),(split,end))
    M,R,representative=1,1,0
    ps=[]
    for p in primes_through(2000):
        assert n%p
        m,local=stable_classes(n,p)
        if M*m>min(hi-lo for lo,hi in halves):
            following=p
            break
        representative+=M*(((local[0]-representative)*pow(M,-1,m))%m)
        M*=m
        R*=len(local)
        ps.append(p)
    rows=[]
    for lo,hi in halves:
        witness=lo+(representative-lo)%M
        assert lo<=witness<hi
        d=witness*witness-n
        assert isqrt(d)**2!=d and all(valuation_condition(d,p) for p in ps)
        rows.append({'low_H_inclusive':lo,'high_H_exclusive':hi,'whole_periods':(hi-lo)//M,
                     'guaranteed_survivors':((hi-lo)//M)*R,'explicit_nonsquare_H':witness})
    return {'primes':len(ps),'last_prime':ps[-1],'first_excluded_prime':following,
            'period':M,'stable_classes_per_period':R,'halves':rows}


if __name__=='__main__':
    n=int(json.loads((HERE.parent/'interval-study'/'cases.json').read_text())['21']['N'])
    result=study(n)
    (HERE/'local_survivors.json').write_text(json.dumps(result,indent=2)+'\n')
    from decimal import Decimal
    print(result['primes'],result['last_prime'],result['first_excluded_prime'],
          'period',f'{Decimal(result["period"]):.4E}')
    for r in result['halves']:
        print(r['whole_periods'],f'{Decimal(r["guaranteed_survivors"]):.6E}')

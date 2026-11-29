"""Verify the published, forward-generated integer witnesses without any factor search."""
import json
from math import gcd,isqrt
from pathlib import Path
from prime_certificates import require,terminal_verifier,verify_chain,proves_composite

ROOT=Path(__file__).resolve().parent
S=1<<1024

def check(name):
    case=json.loads((ROOT/(name+".json")).read_text())
    a,b=case["a"],case["b"]
    h,j=case["h_exponent"],case["difference_exponent"]
    H=1<<h
    k=case["product_xor_bit"]
    p,pp,q,qq=(case[key] for key in ("right_p","left_p","left_q","right_q"))
    x,y=case["left_N"],case["right_N"]
    c=case["fourth_bit_cut"]
    require(p<pp<q<c<qq and pp*q==x and p*qq==y,"incorrect factor order or product")
    require(all(v.bit_length()==1024 for v in (p,pp,q,qq)) and x.bit_length()==y.bit_length()==2048,"wrong size")
    require(c==15*S//16 and q>=7*S//8,"wrong midpoint or parent")
    require(gcd(x,y)==1 and b*p-a*q==1<<j,"cross relation fails")
    require(pp-p==a*H and qq-q==b*H,"incorrect factor offsets")
    require(k==h+j and (x^y)==y-x==1<<k,"incorrect bit difference")
    require((x>>(k+1),x%(1<<k),pp%H,q%H)==(y>>(k+1),y%(1<<k),p%H,qq%H),"different masked features")
    require(isqrt(x)==case["common_isqrt"]==isqrt(y),"different square roots")
    require(q//(S//8)==qq//(S//8)==7,"different initial prefixes")
    if name=="band":
        require(1457*S//2048<=p<pp<1511*S//2048,"narrow source support fails")
        require(1457*S//2048*c<=x<y<=1511*S//2048*c,"outside size-model ambiguity interval")
        threshold_squared=c*c*(1457*S//2048)*(1511*S//2048)
        require(x*x>threshold_squared and y*y>threshold_squared,"model directions differ")
    u,v,w=case["consecutive_tip_primes"]
    require(u<v<w and u*v==case["lower_tip"]<x<y<case["upper_tip"]==v*w,"different tip brackets")
    odds=0
    for l,r in ((u,v),(v,w)):
        for n in range(l+2,r,2):
            require(proves_composite(n),"unverified odd integer in tip gap")
            odds+=1
    primes={"left_p":pp,"left_q":q,"right_p":p,"right_q":qq,"tip_1":u,"tip_2":v,"tip_3":w}
    folder=ROOT/"certificates"/name
    terminal=terminal_verifier(json.loads((folder/"terminal-primes.json").read_text()))
    steps=sum(verify_chain(folder/(key+".json"),n,terminal) for key,n in primes.items())
    print(f"{name}: bit {k}, q gap {b}/2^{1024-h} of scale, certified {len(primes)} primes "
          f"({steps} curve steps), {odds} intervening odd composites",flush=True)
    return odds,steps

if __name__=="__main__":
    for name in ("separated","band"):
        check(name)

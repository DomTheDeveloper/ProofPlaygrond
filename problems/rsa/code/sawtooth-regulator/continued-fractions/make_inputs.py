"""Generate labelled structured and independently sampled comparison products. Solver is separate."""
import json
from hashlib import shake_256
from math import gcd, isqrt
from pathlib import Path

from flint import fmpz

HERE = Path(__file__).resolve().parent


def digits(label, width):
    return int.from_bytes(shake_256(('norm-pencils-v1/'+label).encode()).digest((width+7)//8),'big')%2**width


def small_primes(limit):
    flags = bytearray([1])*(limit+1)
    for r in range(2,isqrt(limit)+1):
        if flags[r]:
            flags[r*r::r] = bytes(len(flags[r*r::r]))
    return [p for p in range(3,limit+1,2) if flags[p]]


def structured(width,s):
    tag = f'structured-{width}'
    a = (1<<(width-1)) + digits(tag+'/a',width-1)
    a = a&~1 if s==1 else a|1
    b = (a + a//64 + digits(tag+'/b',width)%(a//15))|1
    while gcd(a,b)!=1:
        b += 2
    aa,bb = a*a,b*b
    p0 = s*pow(bb,-1,aa)%aa
    q0 = (bb*p0-s)//aa
    # Give each structured input its own starting point across a 1,020-bit range.
    lower = 3*(1<<1022)+digits(tag+'/p-start',1020)
    t = (lower-p0+aa-1)//aa
    if (p0+t*aa)%2==0 or (q0+t*bb)%2==0:
        t += 1
    u,v = p0+t*aa,q0+t*bb
    assert u%2 and v%2
    du,dv = 2*aa,2*bb
    primes = small_primes(40000)
    stride = 65536
    attempted = 0
    while True:
        flags = bytearray([1])*stride
        for ell in primes:
            for x,step in [(u,du),(v,dv)]:
                if step%ell:
                    j = -x*pow(step,-1,ell)%ell
                    flags[j::ell] = bytes(len(flags[j::ell]))
                elif x%ell==0:
                    raise ArithmeticError("inadmissible progression")
        for j,flag in enumerate(flags):
            if flag:
                p,q = u+j*du,v+j*dv
                if fmpz(p).is_probable_prime() and fmpz(q).is_probable_prime():
                    assert p*bb-q*aa==s and p<q and (p*q).bit_length()==2048
                    return dict(label=tag,n=str(p*q),p=str(p),q=str(q),a=str(a),b=str(b),
                                s=s,progression_index=attempted+j)
        attempted += stride
        u += stride*du
        v += stride*dv


def independent(i):
    def prime(side):
        x = 3*(1<<1022)+digits(f'independent-{i}/{side}',1022)
        x |= 1
        while not fmpz(x).is_probable_prime():
            x += 2
        return x
    p,q = sorted([prime('p'),prime('q')])
    assert p!=q and (p*q).bit_length()==2048
    return dict(label=f'independent-{i}',n=str(p*q),p=str(p),q=str(q))


if __name__=='__main__':
    planned = [(96,1),(256,2),(448,-2),(128,-2),(192,2),(320,-2),(384,2),(464,2),(480,-2)]
    keys = [structured(w,s) for w,s in planned]
    keys += [independent(i) for i in range(1,4)]
    target = json.loads((HERE/'target.json').read_text())['n']
    (HERE/'scoring.json').write_text(json.dumps(keys,indent=2)+'\n')
    public = [dict(label=item['label'],n=item['n']) for item in keys]
    public += [dict(label='number-15',n=target)]
    (HERE/'public.json').write_text(json.dumps(public,indent=2)+'\n')

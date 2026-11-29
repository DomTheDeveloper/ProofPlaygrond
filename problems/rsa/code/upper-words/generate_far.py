from hashlib import shake_256
from math import isqrt, gcd
from pathlib import Path
import json
from flint import fmpz

h=512
H=1<<h
C=(H//8)+1
X0=4*H//5 + int.from_bytes(shake_256(b'carry information upper word, November 28 2026').digest(64),'big')%(H//20)
block=250000
small=bytearray([1])*65536
small[0]=small[1]=0
for z in range(2,isqrt(len(small)-1)+1):
    if small[z]:small[z*z::z]=bytes(len(small[z*z::z]))
primes=[x for x in range(3,len(small),2) if small[x]]
def quadpow(t,e,n):
    def mul(x,y):
        a,b=x;c,d=y
        return (a*c-b*d)%n,(a*d+b*c+t*b*d)%n
    acc=(1,0); power=(0,1)
    while e:
        if e&1:acc=mul(acc,power)
        power=mul(power,power); e>>=1
    return acc
for j in range(100):
    start=X0+j*block
    keep=bytearray([1])*block
    for l in primes:
        inv=pow(H,-1,l)
        for rem in ((-inv-start)%l,(inv-C-start)%l):
            keep[rem::l]=bytes(len(keep[rem::l]))
    for i,ok in enumerate(keep):
        if not ok:continue
        x=start+i
        p=H*x+1;q=H*(x+C)-1
        if not (fmpz(p).is_probable_prime() and fmpz(q).is_probable_prime()):continue
        a=next(a for a in range(2,500) if pow(a,(p-1)//2,p)==p-1)
        t=next(t for t in range(3,500) if gcd(t*t-4,q)==1 and quadpow(t,(q+1)//2,q)==(q-1,0))
        data=dict(h=h,c=str(C),x=str(x),p=str(p),q=str(q),n=str(p*q),proth_base=a,lucas_trace=t)
        (Path(__file__).resolve().parents[2] / 'witness' / 'upper-words' / 'upper_word_far.json').write_text(json.dumps(data,indent=2)+'\n')
        print('certificate',h,i+j*block,a,t,p.bit_length(),q.bit_length(),(p*q).bit_length(),flush=True)
        raise SystemExit

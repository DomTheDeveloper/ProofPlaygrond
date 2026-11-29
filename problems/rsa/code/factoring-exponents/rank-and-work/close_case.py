"""Generate and independently certify a balanced, short-gap 2048-bit test fixture."""
from hashlib import sha256
from math import isqrt
from sympy import isprime

def build():
    entropy=int.from_bytes(sha256(b"one-pass-semiprime/proth/close-v1").digest(),"big")
    start=(3<<510) + (entropy<<128) + 1
    prev=None
    for k in range(start,start+200000,2):
        q=(k<<512)+1
        if not isprime(q):
            continue
        for a in range(2,256):
            if pow(a,(q-1)//2,q)==q-1:
                break
        else:
            continue
        if prev is not None:
            old,p,b=prev
            if 32<=k-old<=100:
                n=p*q
                ceiling=isqrt(n)+1
                steps=(p+q)//2-ceiling+1
                assert p.bit_length()==q.bit_length()==1024 and n.bit_length()==2048
                assert k<2**512 and old<2**512 and k%2==old%2==1
                return p,q,dict(k1=str(old),a1=b,k2=str(k),a2=a,e=512,
                                gap_bits=(q-p).bit_length(),predicted_gap_tests=steps)
        prev=k,q,a
    raise ValueError("fixture range exhausted")
def weighted():
    entropy=int.from_bytes(sha256(b"one-pass-semiprime/proth/ratio-v1").digest(),"big")
    kp=(5<<509)+(entropy<<128)+1
    def certificate(k):
        n=(k<<512)+1
        if not isprime(n): return None
        for a in range(2,256):
            if pow(a,(n-1)//2,n)==n-1: return (n,a)
        return None
    for i in range(kp,kp+40000,2):
        P=certificate(i)
        if P is None: continue
        near=(3*i//2)|1
        for j in range(near-49+1,near+49,2):
            if not j%2 or not 32<=abs(3*i-2*j)<=100:
                continue
            Q=certificate(j)
            if Q is None: continue
            p,a=P
            q,b=Q
            assert p.bit_length()==q.bit_length()==1024 and (p*q).bit_length()==2048
            assert i<2**512 and j<2**512
            rad=4*6*p*q
            x=isqrt(rad)
            if x*x<rad: x+=1
            if x%2==0: x+=1
            tests=(3*p+2*q-x)//2+1
            return p,q,dict(k1=str(i),k2=str(j),a1=a,a2=b,e=512,
                            weighted_multiplier=6,gap_bits=(q-p).bit_length(),
                            weighted_gap_bits=abs(3*p-2*q).bit_length(),
                            predicted_gap_tests=tests,plain_gap_tests=str((p+q)//2-isqrt(p*q)))
    raise ValueError("weighted-gap fixture range exhausted")

if __name__=="__main__":
    import argparse
    import json
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--weighted",action="store_true",help="use the 3-to-2 prime ratio")
    args=parser.parse_args()
    p,q,certificate=weighted() if args.weighted else build()
    print(json.dumps(dict(p=str(p),q=str(q),cert=certificate),indent=2))

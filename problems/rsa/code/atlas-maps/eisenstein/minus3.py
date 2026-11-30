"""Fixed -3 residuosity for the promise N=pq=1 mod 3, p,q distinct primes >3."""
from functools import lru_cache
from math import gcd, isqrt


@lru_cache(maxsize=1024)
def admissible(modulus, residue):
    squares = {i*i % modulus for i in range(modulus)}
    return tuple(i for i in range(modulus) if (4*residue-3*i*i) % modulus in squares)


def wheel(n, limit):
    # Build a small wheel for short intervals so setup is counted and bounded.
    step, offsets = 1, [0]
    for m in (64, 5, 7, 11, 13):
        if step*m > max(64, limit//3):
            break
        allowed = admissible(m, n % m)
        inv = pow(step, -1, m)
        offsets = [x+step*((b-x)*inv % m) for x in offsets for b in allowed]
        step *= m
    return step, sorted(offsets)


def eisenstein(n, *, sieve=True, all_reps=False):
    """(representations, square tests). Empty after exhaustion certifies the inert case under the promise."""
    if n <= 1 or n % 6 != 1:
        raise ValueError("requires N=pq=1 mod 6 with distinct primes greater than 3")
    limit = isqrt(n//3)
    step, offsets = wheel(n, limit) if sieve else (1,[0])
    reps, tests = [], 0
    for start in range(0, limit+1, step):
        for residue in offsets:
            b = start+residue
            if b == 0: continue
            if b > limit: break
            z2 = 4*n-3*b*b
            z = isqrt(z2)
            tests += 1
            if z*z == z2 and (z-b)%2 == 0:
                a = (z-b)//2
                if a >= b and a*a + a*b + b*b == n:
                    reps.append((a,b))
                    if not all_reps: return reps,tests
    return reps,tests


def split_certificate(n, bases=range(2,34)):
    """Return a nonidentity cube root of unity or None. None is inconclusive."""
    if n <= 1 or n % 6 != 1:
        raise ValueError("requires a positive promised semiprime congruent to 1 mod 6")
    k=_threes(n-1)
    u=(n-1)//3**k
    for a in bases:
        if gcd(n,a)!=1: continue
        z=pow(a,u,n)
        for _ in range(k):
            if z == 1: break
            zz=pow(z,3,n)
            if zz==1: return z
            z=zz
    return None


def _threes(n):
    k=0
    while n%3==0:
        n//=3
        k+=1
    return k


def factor_from_reps(n,reps):
    (a,b),(c,d)=reps
    g=gcd(a*d-b*c,n)
    return tuple(sorted((g,n//g))) if 1 < g < n else None


def sixth_root(n):
    lo, hi = 0, 1 << ((n.bit_length()+5)//6)
    while hi-lo > 1:
        mid=(lo+hi)//2
        if mid**6<=n: lo=mid
        else: hi=mid
    return hi if hi**6<=n else lo


def convergent(num, den, bound):
    # Last continued-fraction convergent with denominator at most bound.
    p0,p1,q0,q1=0,1,1,0
    while den:
        a,rem=divmod(num,den)
        p2,q2=a*p1+p0,a*q1+q0
        if q2>bound: break
        p0,p1,q0,q1=p1,p2,q1,q2
        num,den=den,rem
    return p1,q1


def norm_arcs(n, *, all_reps=False, max_blocks=None):
    """Return (canonical witnesses, blocks visited, exact line intersections tried)."""
    if n <= 1 or n%6!=1:
        raise ValueError("requires a promised semiprime congruent to 1 mod 6")
    last=isqrt(n//3)
    h=sixth_root(n)
    if max_blocks is not None:
        if max_blocks < 0:
            raise ValueError("max_blocks must be nonnegative")
        last=min(last,h*max_blocks)
    reps=[]
    blocks=lines=0
    for lo in range(1,last+1,h):
        hi=min(last,lo+h-1)
        v0,v1=4*n-3*lo*lo,4*n-3*hi*hi
        j,k=convergent(3*lo,isqrt(v0),h)
        a=j*j+3*k*k
        w0,w1=k*k*v0,k*k*v1
        z0,z1=isqrt(w0),isqrt(w1)
        left=j*lo+z0
        right=j*hi+z1
        low=min(left+(z0*z0!=w0),right+(z1*z1!=w1))
        peak=4*n*j*j
        if peak<=3*a*lo*lo: high=left
        elif peak>=3*a*hi*hi: high=right
        else: high=isqrt(4*n*a//3)
        blocks+=1
        for c in range(low,high+1):
            lines+=1
            det=4*n*a-3*c*c
            r=isqrt(det)
            if r*r!=det: continue
            for num in {c*j+k*r,c*j-k*r}:
                b,rem=divmod(num,a)
                if rem or not lo<=b<=hi: continue
                z,rem=divmod(c-j*b,k)
                if rem or (z-b)%2: continue
                u=(z-b)//2
                if u>=b and u*u+u*b+b*b==n:
                    reps.append((u,b))
                    if not all_reps:return reps,blocks,lines
    return sorted(reps,key=lambda pair:pair[1]),blocks,lines


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description="Fixed -3 test for a product of two distinct primes greater than 3.")
    parser.add_argument("N",type=int)
    parser.add_argument("--all",action="store_true",help="enumerate all canonical norm representations")
    opts=parser.parse_args()
    n=opts.N
    if n<=1 or gcd(n,6)!=1:parser.error("requires a product of two distinct primes greater than 3")
    if n%3==2:
        print(dict(N=n,minus3_is_square=False,sum_mod_3=0))
    else:
        reps,blocks,lines=norm_arcs(n,all_reps=opts.all)
        result=dict(N=n,minus3_is_square=bool(reps),sum_mod_3=(2 if reps else 1),
                    representations=reps,blocks=blocks,lines=lines)
        if opts.all and len(reps)==2:result["factors"]=factor_from_reps(n,reps)
        print(result)

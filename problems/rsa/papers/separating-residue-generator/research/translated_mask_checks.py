"""Counting experiment for one shared CRT mask. This is not a factoring runtime benchmark."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
import json

from collision_generator import primitive_b_range


def prime(n):
    return n > 1 and all(n%d for d in range(2, isqrt(n)+1))


def make_mask(n, prime_list):
    modulus = prod(prime_list)
    if (len(set(prime_list)) != len(prime_list)
        or not all(prime(ell) for ell in prime_list)
        or gcd(n,modulus) != 1):
        raise ValueError("need distinct primes coprime to N")
    local = []
    for ell in prime_list:
        # A zero product of the two primitive coefficients leaves a nonzero trace.
        missing = [0]
        inv = [0] + [pow(t,-1,ell) for t in range(1,ell)]
        for c in range(1,ell):
            image = {(t+c*inv[t]) % ell for t in range(1,ell)}
            missing.append(next(a for a in range(ell) if a not in image))
        cofactor = modulus // ell
        local.append((ell, missing, cofactor*pow(cofactor,-1,ell)))
    @lru_cache(maxsize=modulus)
    def translate(kmod):
        return sum(shift[(kmod*n)%ell]*basis for ell,shift,basis in local) % modulus
    return modulus,translate


def count_menu(n,r,m,prime_list):
    modulus,shift = make_mask(n,prime_list)
    if m % modulus:
        raise ValueError("width must be divisible by the CRT modulus")
    plain_giants = masked_giants = rows = 0
    lower=1+isqrt((n-1)//r)
    upper,diff=isqrt(n-1),isqrt((n-1)//r)
    for a in range(1,isqrt(r)+1):
        for b in primitive_b_range(n,r,a,lower,upper,diff):
            if gcd(a,b)>1: continue
            k=a*b
            center=1+isqrt(4*k*n-1)
            top=isqrt(4*k*n+diff*diff)
            if top<center: continue
            rows+=1
            start=center-(center-shift(k % modulus)) % modulus
            plain_giants+=1+(top-center)//m
            masked_giants+=1+(top-start)//m
    babies=m//modulus*prod(ell-1 for ell in prime_list)
    return dict(modulus=modulus,width=m,rows=rows,plain_babies=m,masked_babies=babies,
                plain_giants=plain_giants,masked_giants=masked_giants,
                plain_total=m+plain_giants,masked_total=babies+masked_giants)


def coverage_checks():
    checks=0
    for n in (35,77,143,221,323,437):
        primes=[p for p in range(2,n) if n%p==0 and prime(p)]
        p,q=primes
        wheels=([],[2],[2,3],[2,3,5]) if n%5 else ([],[2],[2,3])
        for prime_list in wheels:
            M,shift=make_mask(n,prime_list)
            m=M*3
            for a in range(1,10):
                for b in range(a,16):
                    if gcd(a,b)!=1: continue
                    u=a*q+b*p
                    c=1+isqrt(4*a*b*n-1)
                    start=c-(c-shift(a*b%M))%M
                    j,i=divmod(u-start,m)
                    assert j>=0 and 0<=i<m and gcd(i,M)==1
                    beta=2
                    assert pow(beta,a*n+b-start-j*m,p)==pow(beta,i,p)
                    checks+=1
    return checks


if __name__=="__main__":
    n,r,m0=3168138414521164122221,19961,19961
    sets=([],[2],[2,3],[2,3,5],[2,3,5,7],[2,3,5,7,11])
    menus=[count_menu(n,r,((m0+prod(ps)-1)//prod(ps))*prod(ps),ps) for ps in sets]
    print(json.dumps(dict(scope="a priori mark counts, independent of early solver exits",
                          n=n,r=r,true_trace_checks=coverage_checks(),menus=menus),indent=2))

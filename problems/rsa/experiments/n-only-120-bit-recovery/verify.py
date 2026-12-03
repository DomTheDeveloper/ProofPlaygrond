#!/usr/bin/env python3
"""Independent exact arithmetic and deterministic 64-bit primality audit.
Uses neither factor_pair nor the factor-generation helper.
"""
import hashlib, json, sys

# Miller-Rabin base set known to be deterministic on unsigned 64-bit integers.
BASES=(2,325,9375,28178,450775,9780504,1795265022)
def prime_u64(n):
    if n<2:return False
    for small in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n==small:return True
        if n%small==0:return False
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in BASES:
        a%=n
        if not a:continue
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def audit(path):
    rec=json.load(open(path))
    assert len(rec['cases'])==rec['count']==6
    nsuccess=0; seen=set()
    for row in rec['cases']:
        N=int(row['N'])
        assert N.bit_length()==120
        assert row['N_sha256']==hashlib.sha256(str(N).encode()).hexdigest()
        assert N not in seen
        seen.add(N)
        if row['recovered']:
            p,q=map(int,row['factors'])
            assert 1<p<q<N
            assert p.bit_length()==q.bit_length()==60
            assert prime_u64(p) and prime_u64(q)
            assert N%p==N%q==0
            assert N//p==q and N//q==p
            assert p*q==N
            nsuccess+=1
        else:assert row['factors'] is None
    assert nsuccess==sum(r['recovered'] for r in rec['cases'])
    print(f'PASS {nsuccess}/{rec["count"]} factors recovered; all reported 120-bit products, primes, divisions, hashes verified')
    return nsuccess
if __name__=='__main__':
    audit(sys.argv[1] if len(sys.argv)>1 else 'results.json')

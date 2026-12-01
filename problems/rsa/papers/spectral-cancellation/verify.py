#!/usr/bin/env python3
from math import gcd,isqrt
import random, subprocess,json,time, pathlib
from sympy import nextprime
ROOT=pathlib.Path(__file__).resolve().parent
BIN=ROOT/'interval'
N280=int('1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789')
def run(n,L,m,mode):
    t=time.perf_counter();a=subprocess.check_output([str(BIN),str(n),str(L),str(m),mode],text=True).split()
    status,f,w,cpu,muls,shifts=a;f=int(f);assert status!='FOUND' or (1<f<n and n%f==0)
    return dict(status=status,factor=str(f),width=int(w),cpu=float(cpu),wall=time.perf_counter()-t,modmul=int(muls),shifts=int(shifts))
def test():
    rng=random.Random(49280);gchecks=0;pchecks=0;dedchecks=0;windowchecks=0;totals={}
    primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
    for i,q in enumerate(primes):
        for p in primes[i+1:]:
            n=p*q;hist=[0]*n
            for x in range(n):hist[x*x%n]+=1
            c=sum(x*x for x in hist);assert c==4*n-2*(p+q)+1==sum(gcd(x,n) for x in range(n));gchecks+=1
            t=isqrt(n);v=sum(gcd(a,n)-1 for a in range(1,t+1));assert v==(q-1)*(t//q);pchecks+=1
            a=rng.randrange(n);g=gcd(a,n);s=0
            for x in range(n):
                r=a*x%n
                if r:s+=(2*r-n)**2
            assert 3*s==n*(n*n-3*n*g+2*g*g);dedchecks+=1
    for j in range(240):
        m=2**rng.randrange(1,7);q=int(nextprime(rng.randrange(max(100,4*m*m),max(100,4*m*m)+30000)));p=int(nextprime(q+rng.randrange(1,20000)));n=p*q
        if j%2:L=max(1,q-rng.randrange(m*m))
        else:L=rng.randrange(1, min(n-m*m,q*2))
        ans=run(n,L,m,'check');ref=next((gcd(a,n) for a in range(L,L+m*m) if gcd(a,n)>1),1)
        assert ans['status']==('FOUND' if ref>1 else 'EMPTY'),(n,L,m,ref,ans)
        totals[ans['status']]=totals.get(ans['status'],0)+1;windowchecks+=1
    result={'collision_histograms':gchecks,'partial_energy':pchecks,'sawtooth_energy':dedchecks,'window_checks':windowchecks,'window_statuses':totals}
    print(json.dumps(result),flush=True);return result

def bench():
    rows=[];r=isqrt(N280);L=r-10**10
    for m in (512,1024,2048,4096,8192):
        fast=run(N280,L,m,'fast');print('RSA280',m,'fast',fast,flush=True)
        direct=run(N280,L,m,'direct') if m<=4096 else None
        print('RSA280',m,'direct',direct,flush=True)
        rows.append(dict(m=m,L=str(L),fast=fast,direct=direct))
        if fast['status']=='FOUND':break
    return rows
if __name__=='__main__':
    result={'verification':test(),'rsa280':bench()};(ROOT/'results.json').write_text(json.dumps(result,indent=2)+'\n')

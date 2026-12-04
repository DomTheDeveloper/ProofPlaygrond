"""Reproduce exact menu counts and a floating-point independent real-bin check."""
import json
from math import acosh, cosh, exp, floor, gcd, isqrt, log, sqrt
from random import Random


def prefix_counts(limit):
    all_rows = [0]*(limit+1)
    primitive = [0]*(limit+1)
    for a in range(1, limit+1):
        for b in range(1,limit//a+1):
            k = a*b
            all_rows[k] += 1
            primitive[k] += a <= b and gcd(a,b)==1
    for k in range(1,limit+1):
        all_rows[k] += all_rows[k-1]
        primitive[k] += primitive[k-1]
    return all_rows,primitive


def menu_count(r):
    n,m = r**5,r
    d,p = prefix_counts(r)
    whole,pruned = d[r],p[r]
    limit = (n-1)//(16*r**2*m**2)
    for j in range(1,isqrt(limit)+1):
        k = min(r,limit//j**2)
        whole += d[k]
        pruned += p[k]
    counted=marks=wedge_rows=wedge_giants=0
    for b in range(1,isqrt(2*r)+1):
        for a in range(1,min(b,r//b)+1):
            if gcd(a,b)==1:
                counted += 1
                marks += 1+isqrt(limit//(a*b))
                if b<=2*a:
                    wedge_rows+=1
                    wedge_giants+=1+isqrt(limit//(a*b))
    return dict(r=r,all_rows=d[r],primitive_oriented_rows=p[r],all_giants=whole,
                primitive_oriented_giants=pruned,balanced_rows=counted,balanced_giants=marks,balanced_wedge_rows=wedge_rows,balanced_wedge_giants=wedge_giants)


def check_arbitrary_bins():
    # Verify inverse interval lengths with independent direct grid membership.
    rng = Random(366014)
    left,right = -log(2),0.0
    grid_size = 24000
    spacing = (right-left)/grid_size
    trials,max_grid_error,largest_ratio,total_bins = 32,0,0,0
    for trial in range(trials):
        n = rng.randrange(10**7,10**9)
        m = rng.randrange(1,5)
        rows = {}
        while len(rows)<7:
            rows[(rng.randrange(1,9),rng.randrange(1,9))]=[]
        K=0
        for (a,b), intervals in rows.items():
            k = rng.randrange(1,4)
            K+=k
            total_bins += m*k
            A,s=sqrt(a*b*n),log(a/b)
            for _ in range(m*k):
                t=rng.uniform(left,right)
                u=2*A*cosh((t-s)/2)
                start=floor(u)+rng.choice((-1,0,0,1))
                intervals.append((start,start+1))
        inverse=[]
        for (a,b),intervals in rows.items():
            A,s=sqrt(a*b*n),log(a/b)
            for low,high in intervals:
                if high<2*A:
                    continue
                near=2*acosh(max(1,low/(2*A)))
                far=2*acosh(high/(2*A))
                for lo,hi in ((s-far,s-near),(s+near,s+far)):
                    lo,hi=max(left,lo),min(right,hi)
                    if lo<hi:
                        inverse.append((lo,hi))
        last=left
        measured=0
        for lo,hi in sorted(inverse):
            measured+=max(0,hi-max(last,lo))
            last=max(last,hi)
        hits=0
        for j in range(grid_size):
            t=left+(j+0.5)*spacing
            for (a,b),bins in rows.items():
                # Direct evaluation from p and q, avoiding the inverse formula.
                p=sqrt(n)*exp(t/2)
                u=a*(n/p)+b*p
                if any(lo<=u<=hi for lo,hi in bins):
                    hits+=1
                    break
        err=abs(spacing*hits-measured)
        assert err <= (1+len(inverse))*spacing
        analytic=4*sqrt(6)*n**(-0.25)*sqrt(m)*K**0.75+2*sqrt(2)*m*K/sqrt(n)
        assert measured<=analytic+1e-10
        max_grid_error=max(max_grid_error,err)
        largest_ratio=max(largest_ratio,measured/analytic)
    return dict(trials=trials,grid_size=grid_size,unit_bins=total_bins,
                largest_absolute_grid_discrepancy=max_grid_error,
                largest_covered_length_to_bound_ratio=largest_ratio)


def check_wedge():
    primes=[i for i in range(3,504,2) if all(i%d for d in range(2,isqrt(i)+1))]
    checks=0
    for c in (2,3,4):
        for r in (2,3,5,c*c,2*c*c,37,100):
            rows=[(a,b) for a in range(1,isqrt(r)+1)
                  for b in range(a,min(c*a,r//a)+1) if gcd(a,b)==1]
            for p in primes:
                for q in primes:
                    if p<q<=min(c,r)*p:
                        assert any((a*q-b*p)**2*r<p*q for a,b in rows)
                        checks+=1
    return dict(checks=checks,largest_prime=primes[-1],ratio_caps=[2,3,4])


if __name__=='__main__':
    print(json.dumps(dict(counts=[menu_count(r) for r in (100,1000,10000,100000)],
                          balanced_true_witness_checks=check_wedge(),
                          arbitrary_bin_checks=check_arbitrary_bins()),indent=2))

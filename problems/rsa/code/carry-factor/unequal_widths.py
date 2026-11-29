"""Decode carry words without being told either factor width; verify the unequal-degree mean."""
from collections import Counter
from fractions import Fraction
from math import isqrt
from carry_math import BalancedDivisors, carryless, column_mask, exact_mean


def decode_any_shape(n,masks):
    if n > 2 and n % 2 == 0:
        return (2,n//2),0
    pairs=[]
    for mask in dict.fromkeys(masks):
        f=n^mask
        deg=f.bit_length()-1
        if f<1 or f%2==0 or deg<2 or deg>n.bit_length():
            continue
        table=BalancedDivisors(f,deg//2)
        # A single factorization and one degree-counting table serve every shape.
        for d in range(1,deg//2+1):
            count=table.suffix[0][d]
            if count:
                pairs.append((count,d,table))
    pairs.sort(key=lambda item:(item[0],item[1]))
    checks=0
    for count,d,table in pairs:
        for r in table.values(d):
            checks+=1
            if 1<r<n and n%r==0:
                return tuple(sorted((r,n//r))),checks
    return None,checks


def mean_candidate_count(m,n):
    if m>n:
        m,n=n,m
    if m<0:
        raise ValueError('degrees must be nonnegative')
    if m==0:
        return Fraction(1)
    if m==n:
        return exact_mean(m)
    return Fraction((3*m+17)*4**m-8,18*4**m)


def main():
    shapes=products=examples=0
    for m in range(1,7):
        for n in range(m+1,9):
            a=range(2**m+1,2**(m+1),2)
            b=range(2**n+1,2**(n+1),2)
            freq=Counter(carryless(p,q) for p in a for q in b)
            assert sum(x*x for x in freq.values())==len(a)*len(b)*mean_candidate_count(m,n)
            products+=len(a)*len(b)
            shapes+=1
    primes=[x for x in range(3,257,2) if all(x%d for d in range(2,isqrt(x)+1))]
    for i,p in enumerate(primes):
        for q in primes[i+1:]:
            n=p*q; truth=column_mask(p,q)
            assert truth==n^carryless(p,q)
            assert decode_any_shape(n,[truth])[0]==(p,q)
            examples+=1
    print('Unequal-degree shapes',shapes,'ordered word pairs',products,'distinct odd-prime examples',examples)
    print('E[D_2] with larger degree 3 or 8:',mean_candidate_count(2,3),mean_candidate_count(2,8))


def full_panel():
    import csv
    from pathlib import Path
    from statistics import median
    root=Path(__file__).resolve().parent
    ntested=[]
    with (root/'fixtures.csv').open() as inputs, (root/'hidden-widths.csv').open('w') as dest:
        out=csv.writer(dest)
        out.writerow(['id','product_bits','integer_candidates_checked','recovered'])
        for row in csv.DictReader(inputs):
            if row['panel']!='independent':
                continue
            n,p,q=map(int,(row['N'],row['p'],row['q']))
            truth=column_mask(p,q)
            pair,checks=decode_any_shape(n,[truth])
            assert pair==tuple(sorted((p,q)))
            out.writerow([row['id'],n.bit_length(),checks,1])
            ntested.append(checks)
    print('Supplied-carry controls, factor width withheld:',len(ntested),
          'median candidate checks',median(ntested),'maximum',max(ntested))


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full-panel',action='store_true')
    args=parser.parse_args()
    main()
    if args.full_panel:
        full_panel()

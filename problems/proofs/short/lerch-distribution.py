"""Exact finite checks for the Lerch quotient residue classification."""
from collections import Counter
from math import factorial, gcd, lcm

def residue(n, m):
    """Factorial-free expression for sufficiently large representatives."""
    return (sum(pow(i, n-1, m) for i in range(1, n))-n)*pow(n, -2, m)%m

def classes(m, period):
    # Shift an entire period so all exponents exceed the prime-power indices.
    return Counter(residue(n,m) for n in range(period+1,2*period+1)
                   if gcd(n,period)==1)

for m in (2,3,4,6,8,9,12,18,24,27,36,72):
    period=lcm(2*m,6*m)  # a common multiple of the required periods
    counts=classes(m,period)
    assert len(counts)==m and len(set(counts.values()))==1
for r in (5,7,11,13):
    counts=classes(r,r*r*(r-1))
    assert len(set(counts.get(a,0) for a in range(r)))>1
    assert all(counts.get(a,0)%r==r-1 for a in range(r))
for p in (19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
    numerator=sum(i**(p-1) for i in range(1,p))-p-factorial(p-1)
    assert numerator%(p*p)==0
    for m in (8,9,25,27,35,49,72):
        if gcd(p,m)==1:
            assert numerator//(p*p)%m==residue(p,m)
print("Uniform class tables: 12. Nonuniform prime tables: 4. Full integer quotients: 18.")

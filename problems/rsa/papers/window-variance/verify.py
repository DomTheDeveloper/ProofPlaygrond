"""Verify the aggregate window-variance theorem using exact arithmetic."""
from math import gcd, lcm
from fractions import Fraction
J = 200000
phi = list(range(J + 1))
for p in range(2, J + 1):
    if phi[p] == p:
        for k in range(p, J + 1, p):
            phi[k] -= phi[k] // p
A = [0] * (J + 1)
s = 0
scale = 10**24
low = 0
for j in range(1, J + 1):
    s += phi[j]
    A[j] = 2*s - 1
    low += scale*A[j] // (6*j*j*(j+1)*(j+1))
lower = Fraction(low, scale)
upper = Fraction(low+J, scale) + Fraction(1, 6*(J+1))
assert Fraction(88385431441, 10**12) < lower
assert upper < Fraction(88386264771, 10**12)
checks = 0
for m in range(2, 11):
    P = lcm(*range(1, m+1))
    G = [sum(k for k in range(1, m+1) if x % k == 0)-m for x in range(P)]
    for H in range(1, 2*m+1):
        y = sum(G[(j+1)%P] for j in range(H))
        ss = 0
        for x in range(P):
            ss += y*y
            y += G[(x+H+1)%P]-G[(x+1)%P]
        v = sum((H%gcd(a,b))*(gcd(a,b)-H%gcd(a,b))
                for a in range(1,m+1) for b in range(1,m+1))
        assert ss == P*v
        checks += 1
assert checks == 108
print("108 complete-period identities verified")
print("0.088385431441 < C < 0.088386264771")
for m in (32, 256, 4096, 16384, 131072):
    v = sum(A[m//g]*(m%g)*(g-m%g) for g in range(1,m+1))
    print(m, v, format(v/m**3, ".12f"))

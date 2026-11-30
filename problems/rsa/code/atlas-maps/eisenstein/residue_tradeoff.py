"""Find divisors using a supplied factor residue or supplied sum residues.

residue_search uses a balance promise. dyadic_search allows any factor sizes.
Only the benchmark creates primes. Neither search calls a factorization routine.
"""
from dataclasses import dataclass
from math import comb, gcd, isqrt

from sympy import Matrix, Poly, Rational, ZZ, ceiling, floor, isprime, symbols

from eisenstein_blocks import integer_root

Y = symbols("y")


def compatible(n, moduli, sum_residue):
    """Explicit residue classes for a factor under a supplied sum, by prime CRT."""
    roots, modulus = [0], 1
    for ell in moduli:
        if ell < 2 or not isprime(ell) or modulus % ell == 0 or n % ell == 0:
            raise ValueError("expected distinct primes coprime to N")
        local = [a for a in range(ell) if (a*a-sum_residue*a+n) % ell == 0]
        inv = pow(modulus,-1,ell)
        roots = [u + modulus*((a-u)*inv % ell) for u in roots for a in local]
        modulus *= ell
    return modulus, sorted(roots)


def auxiliary(n,m,c,radius,r,threshold_squared,reducer):
    rows = []
    for i in range(r):
        j = min(i,m)
        row = [0]*r
        for k in range(j+1):
            power = i-j+k
            row[power] = n**(m-j)*comb(j,k)*c**(j-k)*radius**power
        rows.append(row)
    if reducer is None:
        reduced = Matrix(rows).lll(delta=Rational(3,4)).tolist()
    else:
        reduced = reducer(rows)
    for v in sorted(reduced,key=lambda a:sum(abs(x) for x in a)):
        if sum(abs(x) for x in v)**2 >= threshold_squared:
            continue
        assert all(x % radius**j == 0 for j,x in enumerate(v))
        q = Poly.from_list([int(v[j])//radius**j for j in reversed(range(r))],Y,domain=ZZ)
        if q.degree() < 1:
            continue
        # Independent check of divisibility in the translated basis.
        shifted = q.shift(-c)
        assert all(int(shifted.nth(j)) % n**(m-j) == 0 for j in range(m))
        return q
    return None


def candidate_roots(poly,lo,hi):
    if poly.degree() == 1:
        d,c = map(int,poly.all_coeffs())
        return [-c//d] if c%d == 0 and lo<=-c//d<=hi else []
    # A rational root in Z must also be a root modulo every prime.
    for prime in (5,7,11):
        coeff = [int(c)%prime for c in poly.all_coeffs()]
        def mod_value(y):
            v = 0
            for k in coeff:
                v = (v*y+k)%prime
            return v
        if all(mod_value(y) for y in range(prime)):
            return []
    ys = set()
    for (a,b),_ in poly.intervals(eps=Rational(1,3),inf=lo,sup=hi):
        for y in range(int(ceiling(a)),int(floor(b))+1):
            if poly.eval(y)==0:ys.add(y)
    return sorted(ys)


@dataclass
class Stats:
    classes:int=0
    calls:int=0
    certificates:int=0
    singletons:int=0
    values_in_classes:int=0


def scan_band(n,modulus,classes,m,r,x,threshold_squared,low,high,stats,reducer):
    offset = pow(modulus,-1,n)
    found = set()
    for u in sorted(set(int(v)%modulus for v in classes)):
        first = -((u-low)//modulus)
        last = (high-u)//modulus
        if first>last:continue
        stats.classes += 1
        stats.values_in_classes += last-first+1
        def check(a,b):
            mid = (a+b)//2
            radius = max(1,mid-a,b-mid)
            c = (u*offset+mid)%n
            if c > n//2:c -= n
            stats.calls += 1
            poly = auxiliary(n,m,c,radius,r,threshold_squared,reducer)
            if poly is None and a<b:
                check(a,mid)
                check(mid+1,b)
                return
            if poly is None:
                stats.singletons += 1
                ys = [0]
            else:
                stats.certificates += 1
                ys = candidate_roots(poly,a-mid,b-mid)
            for y in ys:
                candidate = u+modulus*(mid+y)
                if 1<candidate<n and n%candidate==0:found.add(candidate)
        for a in range(first,last+1,2*x+1):
            check(a,min(last,a+2*x))
    return found


def residue_search(n,modulus,classes,m=2,*,reducer=None):
    """Scan the balanced interval completely, return larger factors in these classes."""
    if n < 2 or m < 1 or modulus < 1 or gcd(n,modulus)!=1:
        raise ValueError("expected positive multiplicity and modulus coprime to N")
    stats = Stats()
    x = max(1,integer_root(n**m,4*m+2))
    found = scan_band(n,modulus,classes,m,2*m+1,x,n**m,isqrt(n)+1,isqrt(4*n),stats,reducer)
    return sorted(found),stats


def dyadic_search(n,modulus,classes,*,rank=None,reducer=None):
    """Search 2..floor(sqrt(N)); a class for either factor suffices for semiprimes.

    The default rank ceil(log2(N)) gives the uniform proof. A smaller rank is
    useful experimentally; every resulting certificate still gets verified.
    stats.classes counts nonempty class/size-band pairs in this mode.
    """
    if n<2 or modulus<1 or gcd(modulus,n)!=1:
        raise ValueError("expected N>=2 and positive modulus coprime to N")
    length=(n-1).bit_length()
    r=max(3,length) if rank is None else rank
    if r<3:raise ValueError("rank must be at least three")
    residues={int(u)%modulus for u in classes if gcd(int(u),modulus)==1}
    residues |= {n*pow(u,-1,modulus)%modulus for u in residues}
    end=isqrt(n)
    found=set()
    stats=Stats()
    for h in range(1,end.bit_length()):
        low=1<<h
        high=min(end,2*low-1)
        m=min(r-1,max(1,r*h//length))
        x_power=low**(2*m*r)//n**(m*(m+1))
        x=max(1,integer_root(x_power,r*(r-1)))
        if x<4:
            for u in residues:
                first=low+(u-low)%modulus
                if first>high:continue
                stats.classes+=1
                count=1+(high-first)//modulus
                stats.values_in_classes+=count
                stats.singletons+=count
                for candidate in range(first,high+1,modulus):
                    if n%candidate==0:found.add(candidate)
            continue
        found.update(scan_band(n,modulus,residues,m,r,x,low**(2*m),
                               low,high,stats,reducer))
    return sorted(found),stats

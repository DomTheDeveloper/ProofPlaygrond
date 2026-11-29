"""Exact counts and geometric coverage on explicitly generated mathematical controls."""
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from random import Random
import json


def bit(x, i):
    return (x >> i) & 1


def check_tree(k):
    modulus = 1 << k
    m = k - 1
    both = total_misses = 0
    for residue in range(1, modulus, 2):
        exact = soft = 0
        for u in range(1, modulus, 2):
            v = residue * pow(u, -1, modulus) % modulus
            carries = 0
            equal = misses = 0
            for i in range(1, k):
                base = carries + sum(bit(u, j) * bit(v, i-j) for j in range(1, i))
                a, b = bit(u, i), bit(v, i)
                # A freely varying legal forecast, using just the allowed information.
                lower_mask = (1 << i) - 1
                guess = bit((u & lower_mask) + 3*(v & lower_mask) + residue, i)
                ambiguous = (base & 1) == bit(residue, i)
                assert ambiguous == (a == b)
                forecast = (base + (2*guess if ambiguous else 1)) // 2
                carries, out = divmod(base+a+b, 2)
                assert out == bit(residue, i)
                equal += ambiguous
                misses += forecast != carries
            exact += (1 << equal) if misses == 0 else 0
            soft += 4**(m-equal) * 6**(equal-misses) * 2**misses
            both += 1 << equal
            total_misses += misses
        assert exact == 2**m and soft == 8**m
    assert both == 6**m and 4*total_misses == m*4**m
    return {"window": k, "ordered_pairs": 4**m, "exact_mass_sum": both,
            "forecast_misses": total_misses}


def roots_floor(n, e):
    """Integer e-th root by bisection."""
    lo, hi = 0, 1 << ((n.bit_length()+e-1)//e)
    while lo + 1 < hi:
        mid = (lo+hi)//2
        if mid**e <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi**e <= n else lo


def ratios(limit=12):
    return [(a,b) for b in range(1, limit+1) for a in range(b,2*b+1) if gcd(a,b)==1]


def centers(n, menu):
    # Floor of (a-b)*sqrt(n/(a*b)) by integer arithmetic.
    return sorted({isqrt((a-b)**2 * n // (a*b)) for a,b in menu})


def split_small(n, candidates, radius):
    """Elementary exact scan for the finite, small-input experiment only."""
    for center in candidates:
        lo = max(0, center-radius)
        for gap in range(lo + lo%2, center+radius+1, 2):
            sq = gap*gap+4*n
            root = isqrt(sq)
            if root*root == sq:
                p = (root+gap)//2
                if 1 < p < n and n%p == 0:
                    return tuple(sorted((p,n//p)))
    return None


def prime(n):
    if n < 2 or n%2 == 0:
        return n == 2
    return all(n%d for d in range(3,isqrt(n)+1,2))


def draw_prime(rng, width):
    while True:
        x = rng.randrange(1 << (width-1),1 << width) | 1
        if prime(x):
            return x


def small_controls(menu):
    rows=[]
    first_miss=None
    for w in (10,14,18,22):
        seen=set()
        rng=Random(20261128+w)
        hit=0
        for _ in range(64):
            while True:
                p,q=sorted((draw_prime(rng,w),draw_prime(rng,w)))
                if p<q and p*q not in seen:
                    seen.add(p*q)
                    break
            n=p*q
            cs=centers(n,menu)
            radius=roots_floor(n,4)
            result=split_small(n,cs,radius)
            distance=min(abs(c-(q-p)) for c in cs)
            assert (distance<=radius) == (result is not None)
            if result:
                assert result==(p,q)
                hit+=1
            elif first_miss is None:
                first_miss=dict(p=p,q=q,n=n,radius=radius,distance=distance,gap=q-p)
        rows.append(dict(factor_bits=w,samples=len(seen),recovered=hit))
    return rows,first_miss


def large_controls(menu):
    path=Path(__file__).with_name("controls.json")
    if not path.exists():
        return []
    rows=[]
    for old in json.loads(path.read_text()):
        n,p,q=map(int,(old["n"],old["p"],old["q"]))
        assert p*q==n
        gap=abs(p-q)
        e=min(abs(c-gap) for c in centers(n,menu))
        radius=roots_floor(n,4)
        rows.append(dict(size=n.bit_length(),index=old["index"],family=old["family"],
                         covered=e<=radius,error_bits=e.bit_length(),radius_bits=radius.bit_length()))
    return rows


def budget_certificates():
    m=1023
    rows=[]
    for s,d,b in [(0,0,599),(8,80,536),(32,20,413),(64,9,294)]:
        threshold=Fraction(3,2)**m if d==0 else Fraction(3*d+1,2*d+2)**m / d**s
        assert 2**(b-1)<threshold<=2**b
        rows.append(dict(misses=s,advice_bits_at_least=b,d=d))
    return rows


def main():
    menu=ratios()
    small,miss=small_controls(menu)
    large=large_controls(menu)
    results=dict(exhaustive=[check_tree(k) for k in range(2,9)],advice=budget_certificates(),
                 ratio_menu_size=len(menu),small=small,first_miss=miss,large=large)
    print(json.dumps(results,indent=2))


if __name__=="__main__":
    main()

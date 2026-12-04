"""Exhaustive prime-pair checks of the complete exponent-window theorem, without external packages."""
import argparse
from collections import Counter
from fractions import Fraction
import json
from math import gcd, isqrt


def primes_through(bound):
    return [p for p in range(3, bound + 1, 2) if all(p % d for d in range(2, isqrt(p) + 1))]


def orders_mod_prime(p):
    orders = [0]*p
    for a in range(1, p):
        cur, e = a, 1
        while cur != 1:
            cur, e = cur*a % p, e+1
        orders[a] = e
    return orders


def predicted_misses(h):
    counts = []
    for d in range(1, h+1):
        if h % d == 0:
            counts.append(sum(gcd(i, d) == 1 for i in range(1, d+1)))
    return sum(v*v for v in counts)


def census(prime_bound=101, literal_bound=31):
    primes = primes_through(prime_bound)
    orders = {p: orders_mod_prime(p) for p in primes}
    classes = {k: [] for k in ("all", "excluding_15", "balanced_excluding_15", "q_lt_2p_minus_1")}
    rows = []
    literal_total = cutoff_checks = 0
    for i, q in enumerate(primes):
        for p in primes[:i]:
            n = p*q
            units = (p-1)*(q-1)
            freq_p, freq_q = Counter(orders[p][1:]), Counter(orders[q][1:])
            misses = sum(c*freq_q[d] for d,c in freq_p.items())
            first_hist = Counter()
            for a,l in freq_p.items():
                for b,r in freq_q.items():
                    if a!=b:
                        first_hist[min(a,b)] += l*r
            observed = local_p = local_q = equal = 0
            for cutoff in range(isqrt(n)+1):
                observed += first_hist[cutoff]
                local_p += freq_p[cutoff]
                local_q += freq_q[cutoff]
                equal += freq_p[cutoff]*freq_q[cutoff]
                assert observed == units-((p-1)-local_p)*((q-1)-local_q)-equal
                cutoff_checks += 1
            assert misses == predicted_misses(gcd(p-1,q-1))
            h = gcd(p-1,q-1)
            u, v = (p-1)//h, (q-1)//h
            cheap_rate = Fraction(u+v-2,u*v)
            assert Fraction(1,2*u) <= cheap_rate <= Fraction(2,u)
            strict = sum(l*r for a,l in freq_p.items() for b,r in freq_q.items() if a%b and b%a)
            a_div_b = sum(freq_q[t]*gcd(t,p-1) for t in freq_q)
            b_div_a = sum(freq_p[t]*gcd(t,q-1) for t in freq_p)
            assert strict == units-a_div_b-b_div_a+misses
            if q <= literal_bound:
                cheap_direct = 0
                misses_direct = 0
                for x in range(1,n):
                    if gcd(x,n) != 1:
                        continue
                    cheap_direct += 1 < gcd(pow(x,n-1,n)-1,n) < n
                    a,b = orders[p][x%p], orders[q][x%q]
                    first = None
                    z = 1
                    for e in range(1,isqrt(n)+1):
                        z = z*x % n
                        g = gcd(z-1,n)
                        if 1 < g < n:
                            first=e
                            break
                    assert first == (None if a == b else min(a,b))
                    misses_direct += first is None
                    literal_total += 1
                assert misses_direct == misses and Fraction(cheap_direct,units) == cheap_rate
            rate = Fraction(units-misses,units)
            classes["all"].append((rate,n))
            if n!=15:classes["excluding_15"].append((rate,n))
            if n!=15 and q<=2*p:classes["balanced_excluding_15"].append((rate,n))
            if q<2*p-1:classes["q_lt_2p_minus_1"].append((rate,n))
            rows.append(dict(p=p,q=q,N=n,units=units,equal_order_misses=misses,success=str(rate),single_exponent_success=str(cheap_rate),
                             strict_unrestricted_success=str(Fraction(strict,units))))
    minima={}
    for name,group in classes.items():
        v=min(x for x,n in group)
        minima[name]=dict(success=str(v),N=[n for x,n in group if x==v])
    return dict(prime_bound=prime_bound,literal_bound=literal_bound,pairs=len(rows),
                unit_pairs_counted=sum(row["units"] for row in rows),literal_units=literal_total,cutoff_checks=cutoff_checks,
                minimum_success_fraction=minima,rows=rows)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--prime-bound",type=int,default=101)
    p.add_argument("--literal-bound",type=int,default=31)
    args = p.parse_args()
    print(json.dumps(census(args.prime_bound,args.literal_bound),indent=2))

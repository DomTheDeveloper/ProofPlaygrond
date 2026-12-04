"""Find every small reduced ratio (p-1):(q-1) by an exact discriminant test on N."""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd, isqrt


def recover(n, k):
    if n < 2 or k < 1:
        raise ValueError("positive integer bounds required")
    for u in range(1, isqrt(k)+1):
        for v in range(u+1, k//u+1):
            if gcd(u, v) != 1:
                continue
            d = (u-v)**2 + 4*u*v*n
            root = isqrt(d)
            if root*root != d:
                continue
            h, remainder = divmod(root-u-v, 2*u*v)
            if remainder or h <= 0:
                continue
            p, q = u*h+1, v*h+1
            if 1 < p < q and p*q == n:
                return p, q
    return None


def verify():
    primes = [p for p in range(3, 350, 2) if all(p%d for d in range(2, isqrt(p)+1))]
    def phi(d):
        return sum(gcd(t,d)==1 for t in range(1,d+1))
    phi2 = [0]+[phi(d)**2 for d in range(1,350)]
    cases = pair_count = 0
    maximum = Fraction(0)
    balanced_max = Fraction(0)
    for i, p in enumerate(primes):
        for q in primes[i+1:]:
            pair_count += 1
            m,n = p-1,q-1
            g = gcd(m,n)
            fail = Fraction(sum(phi2[d] for d in range(1,g+1) if g%d==0), m*n)
            uv = (m//g)*(n//g)
            maximum = max(maximum, fail)
            if q < 2*p-1:
                balanced_max = max(balanced_max, fail)
            assert fail <= Fraction(1, 2*uv)
            for k in (1, 2, 8, 31, 128):
                pair = recover(p*q,k)
                assert pair == ((p,q) if uv <= k else None)
                if pair is None:
                    assert fail <= Fraction(1, 2*(k+1))
                cases += 1
    assert maximum == Fraction(1,4) and balanced_max == Fraction(1,12)
    return dict(prime_pairs=pair_count,cap_checks=cases,maximum_failure=str(maximum),
                strict_balanced_maximum=str(balanced_max),
                guaranteed_order_success_after_miss="1 - 1/(2(K+1))")


if __name__ == "__main__":
    import json
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("N", nargs="?", type=lambda s: int(s, 0))
    parser.add_argument("--k", type=int, default=256)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        output = verify()
    elif args.N is None:
        parser.error("supply N")
    else:
        out = recover(args.N, args.k)
        output = {"pair_hex": [hex(v) for v in out] if out else None}
    print(json.dumps(output, indent=2))

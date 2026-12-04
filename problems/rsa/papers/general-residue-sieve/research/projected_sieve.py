"""The public exponent N-1 removes every common predecessor factor before an order search."""
import argparse
import json
from math import gcd, isqrt
from random import Random, SystemRandom
from time import perf_counter

from collision_sieve import compact, power_samples, solve
from orbit_sieve import coordinates, exponent_at, full_width

try:
    from flint import fmpz
except ImportError:
    fmpz = int


def recover(n, max_width=None, rng=None):
    if n < 15 or n % 2 == 0 or isqrt(n)**2 == n:
        raise ValueError("expected a product of two distinct odd primes")
    if max_width is not None and max_width < 1:
        raise ValueError("max_width must be positive")
    cap = full_width(n) if max_width is None else min(max_width, full_width(n))
    rng = SystemRandom() if rng is None else rng
    started = perf_counter()
    mod = fmpz(n)
    draws = 0
    while True:
        a = rng.randrange(1,n)
        draws += 1
        d = gcd(a,n)
        if d>1:
            return dict(status="factored", bits=n.bit_length(), draws=draws, source="base_gcd",
                        base=a, rounds=[], seconds=perf_counter()-started, **coordinates(n,d))
        b = int(pow(fmpz(a), n-1, mod))
        if b != 1: break
    rounds = []
    width = 1
    record = dict(bits=n.bit_length(), draws=draws, base=a, projected_base=b, rounds=rounds)
    while True:
        points = power_samples(n,b,width)
        shot = solve(n,points)
        rounds.append(dict(width=width,distinct=shot["distinct"],gcd_calls=shot["gcd_calls"]))
        if shot["status"] == "factor":
            i,j=shot["indices"]
            e=abs(exponent_at(i,width)-exponent_at(j,width))
            residue=int((pow(fmpz(b),e,mod)-1)%mod)
            factor=gcd(n,residue)
            assert 0<residue<n and factor==shot["factor"] and 0<e<=width*width
            return dict(**record,status="factored",source="projected_orders",exponent=e,
                        residue=residue,seconds=perf_counter()-started,**coordinates(n,factor))
        if width==cap:
            return dict(**record,status="bounded_miss",seconds=perf_counter()-started)
        width=min(2*width,cap)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("N",type=lambda s:int(s,0))
    ap.add_argument("--max-width",type=int,required=True,help="set 0 for the complete search")
    ap.add_argument("--seed",type=int)
    args=ap.parse_args()
    print(json.dumps(compact(recover(args.N,None if args.max_width==0 else args.max_width,
                                     None if args.seed is None else Random(args.seed))),indent=2))

"""N-only signed projected-order search on the norm-one torus x²−D y²=1."""
import argparse
import json
from math import gcd, isqrt
from random import Random, SystemRandom
from time import perf_counter

from collision_sieve import compact, solve
from orbit_sieve import coordinates, exponent_at
from vector_collision import solve_vectors

try:
    from flint import fmpz
except ImportError:
    fmpz = int


def jacobi(a,n):
    if n < 1 or not n%2:
        raise ValueError("positive odd denominator required")
    a %= n
    sign = 1
    while a:
        while not a%2:
            a //= 2
            if n%8 in (3,5):
                sign = -sign
        if a%4 == n%4 == 3:
            sign = -sign
        a,n = n%a,a
    return sign if n==1 else 0


class Torus:
    def __init__(self,n,d):
        self.n = fmpz(n)
        residue = d % n
        self.d = fmpz(residue if 2*residue < n else residue-n)

    def mul(self,a,b):
        x,y = a
        u,v = b
        return (x*u+self.d*(y*v%self.n))%self.n, (x*v+y*u)%self.n

    def square(self,a):
        x,y = a
        return (2*x*x-1)%self.n, 2*x*y%self.n

    def power(self,a,e):
        out = (fmpz(1), fmpz(0))
        for bit in bin(e)[2:]:
            out = self.square(out)
            if bit=='1':
                out = self.mul(out,a)
        return out

    def norm_one(self,a):
        x,y = a
        return (x*x-self.d*(y*y%self.n))%self.n == 1

    def quotient(self,x,y,norm_inverse):
        n,d = self.n,self.d
        v = fmpz(norm_inverse)
        return ((x*x+d*(y*y%n))%n)*v%n, ((2*x*y)%n)*v%n

    def marks(self,a,w):
        out = []
        now = (fmpz(1),fmpz(0))
        for _ in range(w):
            out.append(tuple(map(int,now)))
            now = self.mul(now,a)
        stride = now
        for _ in range(w):
            out.append(tuple(map(int,now)))
            now = self.mul(now,stride)
        return out


def sample_projection(n,d,rng):
    g = gcd(n,d)
    if g != 1:
        if g==n:
            raise ValueError("D must be nonzero modulo N")
        return None, dict(status="factored", source="discriminant_gcd", D=d,
                          **coordinates(n,g))
    arithmetic = Torus(n,d)
    j = jacobi(d,n)
    tries = 0
    while True:
        x,y = rng.randrange(n),rng.randrange(n)
        tries += 1
        norm = (x*x-d*(y*y%n))%n
        h = gcd(n,norm)
        if h == n:
            continue
        if h != 1:
            return None, dict(status="factored", source="norm_gcd", D=d, J=j,
                              draw_count=tries, seed_xy=[x,y], norm=norm, **coordinates(n,h))
        point = arithmetic.quotient(fmpz(x),fmpz(y),pow(norm,-1,n))
        projected = arithmetic.power(point,n-j)
        if projected != (1,0):
            if not arithmetic.norm_one(point) or not arithmetic.norm_one(projected):
                raise ArithmeticError("torus equation violated")
            return (arithmetic,projected), dict(D=d,J=j,draw_count=tries,
                  seed_xy=[x,y], original_point=list(map(int,point)),
                  projected_point=list(map(int,projected)))


def window(n,arithmetic,point,w):
    marks = arithmetic.marks(point,w)
    match = solve_vectors(n,marks)
    if match["status"]=="vector_pair":
        i,j = match["pair"]
        h = match["factor"]
        coord = next(c for c in (0,1) if 1<gcd(n,marks[i][c]-marks[j][c])<n)
        tag = "torus_vector"
    elif "incidental_scalar_factor" in match:
        coord = match["projected_coordinate"]
        shot = solve(n,[row[coord] for row in marks])
        i,j = shot["indices"]
        h = shot["factor"]
        tag = "torus_coordinate"
    else:
        return None
    diff = (marks[i][coord]-marks[j][coord])%n
    if gcd(diff,n)!=h:
        raise ArithmeticError("coordinate witness failed")
    return dict(status="factored",source=tag, width=w, indices=[i,j],
                exponents=[exponent_at(t,w) for t in (i,j)], coordinate=coord,
                points=[marks[i],marks[j]], residue=diff, **coordinates(n,h))


def recover(n,D=None,max_width=None,rng=None,shots=4):
    """Fixed D or fresh random D per shot. Uses only N and public settings."""
    if n<15 or n%2==0 or isqrt(n)**2==n:
        raise ValueError("expected the product of distinct odd primes")
    if shots<1 or (max_width is not None and max_width<1):
        raise ValueError("budgets must be positive")
    start = perf_counter()
    near = isqrt(n+1)
    if near*near==n+1:
        return dict(status="factored",source="twin",bits=n.bit_length(),rounds=[],
                    seconds=perf_counter()-start,**coordinates(n,near-1))
    complete = isqrt(isqrt(n)) + 1  # ceil sqrt(floor sqrt(N)+1)
    cap = complete if max_width is None else min(complete,max_width)
    rng = SystemRandom() if rng is None else rng
    fixed = None
    rounds = []
    width = 1
    while True:
        for _ in range(1 if D is not None else shots):
            if fixed is None:
                d = D if D is not None else rng.randrange(1,n)
                pair,details = sample_projection(n,d,rng)
                if not pair:
                    return dict(**details,bits=n.bit_length(),rounds=rounds,seconds=perf_counter()-start)
                if D is not None:
                    fixed = pair,details
            else:
                pair,details = fixed
            arithmetic,point = pair
            result = window(n,arithmetic,point,width)
            rounds.append(dict(width=width,D=details["D"],J=details["J"],draw_count=details["draw_count"]))
            if result:
                return dict(**details,**result,bits=n.bit_length(),rounds=rounds,seconds=perf_counter()-start)
        if width==cap:
            return dict(status="bounded_miss",bits=n.bit_length(),rounds=rounds,seconds=perf_counter()-start)
        width = min(2*width,cap)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('N',type=lambda s:int(s,0));cli.add_argument('--D',type=int)
    cli.add_argument('--max-width',type=int,required=True,help="use 0 for the complete window")
    cli.add_argument('--seed',type=int);cli.add_argument('--shots',type=int,default=4)
    args=cli.parse_args()
    print(json.dumps(compact(recover(args.N,D=args.D,max_width=args.max_width or None,
                          rng=Random(args.seed) if args.seed is not None else None,shots=args.shots)),indent=2))

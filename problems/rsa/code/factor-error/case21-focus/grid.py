"""Exact empty-interval checks at the public estimates of case 21."""

import argparse
import csv
import gzip
import json
from functools import lru_cache
from math import isqrt
from pathlib import Path
from time import perf_counter

HERE = Path(__file__).resolve().parent
CASES = json.loads((HERE.parent / 'interval-study' / 'cases.json').read_text())
N = int(CASES['21']['N'])
B = 1 << 1024
BLOCK = 1 << 16
MASK = (1 << BLOCK) - 1
MODULI = (64, 63, 55, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
          71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137)


def ceildiv(x, y):
    return -(-x // y)


def ceilsqrt(x):
    return isqrt(x - 1) + 1 if x else 0


def public_centers(n=N):
    scale = 1 << 1152
    ratio_low = (B*B*scale) // n
    ratio_high = ceildiv(B*B*scale, n)
    # The common ratio is (B^2/N)^(1/4096). All dyadic bounds face outwards.
    for _ in range(12):
        ratio_low = isqrt(ratio_low*scale)
        ratio_high = ceilsqrt(ratio_high*scale)
    lower = n*scale // B
    upper = ceildiv(n*scale, B)
    def harmonic(x, y):
        den = scale*(x+y)
        return (4*x*y+den)//(2*den)
    def geometric(x, y):
        return (isqrt(4*x*y) + scale)//(2*scale)
    root_low = isqrt(n*scale*scale)
    root_high = ceilsqrt(n*scale*scale)
    whole_harmonic = harmonic(lower,root_low)
    assert whole_harmonic == harmonic(upper,root_high)
    yield 'whole-harmonic', 0, whole_harmonic
    yield 'midpoint-floor', 0, isqrt(isqrt(n**3//(B*B)))
    # H(n)=2n/(B+sqrt(n)) is the full-band harmonic estimate. Apply each
    # supplied control's observed multiplier p_i/H(n_i) to H(n).
    for label in ('19','20'):
        control = int(CASES[label]['N'])
        control_p = int(CASES[label]['p'])
        assert control_p*int(CASES[label]['q']) == control
        scaled_root = isqrt(control*scale*scale)
        num_low = n*control_p*(B*scale+scaled_root)
        num_high = n*control_p*(B*scale+ceilsqrt(control*scale*scale))
        den_low = control*(B*scale+root_low)
        den_high = control*(B*scale+root_high)
        rounded = (2*num_low+den_high)//(2*den_high)
        assert rounded == (2*num_high+den_low)//(2*den_low)
        yield 'transfer-'+label, 0, rounded
    for i in range(2048):
        next_lower = lower*ratio_low//scale
        next_upper = ceildiv(upper*ratio_high,scale)
        for name, fn in (('grid-harmonic',harmonic), ('grid-geometric',geometric)):
            rounded = fn(lower,next_lower)
            assert rounded == fn(upper,next_upper)
            yield name, i+1, rounded
        lower,upper = next_lower,next_upper
    assert lower <= root_low <= root_high <= upper


def height_bounds(n, lo, hi, a, b):
    left = a*lo*lo+b*n
    right = a*hi*hi+b*n
    mx = max(left//lo,right//hi)
    if a*lo*lo <= b*n <= a*hi*hi:
        mn = ceilsqrt(4*a*b*n)
    else:
        mn = min(ceildiv(left,lo),ceildiv(right,hi))
    return mn, mx


def choose_slope(n, center, radius):
    target = isqrt(center//radius)
    num,den = n,center*center
    a0,b0,a1,b1 = 0,1,1,0
    proposals = []
    while den:
        quotient,rem = divmod(num,den)
        a2,b2 = quotient*a1+a0,quotient*b1+b0
        if b2 >= target:
            if b1:
                k = (target-b0)//b1
                for j in range(max(1,k-1),min(quotient,k+1)+1):
                    proposals.append((j*a1+a0,j*b1+b0))
            proposals.append((a2,b2))
            break
        proposals.append((a2,b2))
        num,den = den,rem
        a0,b0,a1,b1 = a1,b1,a2,b2
    candidates = []
    for a,b in proposals[-7:]:
        mn,mx = height_bounds(n,center-radius,center+radius,a,b)
        candidates.append((mx-mn,a,b,mn,mx))
    _,a,b,mn,mx = min(candidates)
    return a,b,mn,mx


@lru_cache(maxsize=None)
def squares(modulus):
    return {x*x%modulus for x in range(modulus)}


@lru_cache(maxsize=None)
def wheel(modulus, constant, parity):
    sq = squares(modulus)
    word = sum(1 << j for j in range(modulus) if ((parity+2*j)**2-constant)%modulus in sq)
    if word == (1<<modulus)-1:
        return None
    repeats = ceildiv(BLOCK+modulus,modulus)
    return word * (((1 << (repeats*modulus))-1)//((1 << modulus)-1))


def check_heights(n, a, b, low_s, high_s, lo, hi):
    parity = (a+b)%2
    first = low_s + (parity-low_s)%2
    count = max(0,(high_s-first)//2+1)
    constant = 4*a*b*n
    tables = [(m,w) for m in MODULI if (w:=wheel(m,constant%m,parity)) is not None]
    survivors = []
    exact_checks = 0
    for block in range(0,count,BLOCK):
        length = min(BLOCK,count-block)
        remaining = MASK if length==BLOCK else (1<<length)-1
        offset = (first-parity)//2+block
        for m,pattern in tables:
            remaining &= pattern >> (offset%m)
            if not remaining:
                break
        while remaining:
            bit = remaining & -remaining
            s = first + 2*(block+bit.bit_length()-1)
            remaining ^= bit
            exact_checks += 1
            delta = s*s-constant
            if delta < 0:
                continue
            root = isqrt(delta)
            if root*root==delta:
                for numerator in (s-root,s+root):
                    p,r = divmod(numerator,2*a)
                    if r==0 and lo<=p<=hi and p>1 and n%p==0:
                        survivors.append(p)
    return count,exact_checks,sorted(set(survivors))


def run(radius_bits, limit=None):
    radius = 1 << radius_bits
    clock = perf_counter()
    listings = list(public_centers())
    if limit:
        listings = listings[:limit]
    rows = []
    totals = {}
    for kind,index,center in listings:
        a,b,mn,mx = choose_slope(N,center,radius)
        lo,hi = center-radius,center+radius
        heights,exact,found = check_heights(N,a,b,mn,mx,lo,hi)
        rows.append((kind,index,center,a,b,mn,mx,heights,exact,' '.join(map(str,found))))
        group = totals.setdefault(kind, {'centers':0,'heights':0,'integer_square_roots':0,'factors':[]})
        group['centers'] += 1
        group['heights'] += heights
        group['integer_square_roots'] += exact
        group['factors'].extend(found)
    if not limit:
        centers=sorted(r[2] for r in rows)
        assert all(x+radius<y-radius for x,y in zip(centers,centers[1:]))
        assert centers[0]-radius>=ceildiv(N,B-1) and centers[-1]+radius<=isqrt(N)
        with gzip.open(HERE/'grid-certificates.csv.gz','wt',newline='') as stream:
            writer=csv.writer(stream)
            writer.writerow(('kind','index','center','a','b','min_s','max_s','parity_heights','integer_square_roots','divisors'))
            writer.writerows(rows)
    answer={'radius_bits':radius_bits,'centers':len(rows),'groups':totals,'seconds':perf_counter()-clock}
    if not limit:
        (HERE/'grid-results.json').write_text(json.dumps(answer,indent=2)+'\n')
    print(json.dumps(answer),flush=True)
    return answer


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--radius-bits',type=int,default=358)
    args.add_argument('--sample',type=int)
    opt=args.parse_args()
    run(opt.radius_bits,opt.sample)

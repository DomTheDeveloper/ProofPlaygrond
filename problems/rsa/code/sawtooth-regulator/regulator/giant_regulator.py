"""Certify a real quadratic regulator or a lower bound using a covered interval of ideal distances."""
import argparse
from dataclasses import dataclass
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction
from math import gcd, isqrt, log1p, sqrt
from pathlib import Path
from time import perf_counter
from midpoint import Infrastructure


def bezout(x, y):
    if y == 1:
        return 1, 0, 1
    g = gcd(x,y)
    m = y//g
    a = pow(x//g,-1,m) if m>1 else 0
    return g,a,(g-a*x)//y


def primitive_product(n, p, q, u, v):
    """Primitive lattice representing (q,p+sqrt(n))*(v,u+sqrt(n))."""
    g = gcd(q,v)
    if g == 1:
        t = ((u-p)*pow(q,-1,v))%v if v>1 else 0
        return p+q*t,q*v
    _,a,b = bezout(q,v)
    content,e,f = bezout(g,p+u)
    new_q = q*v//(content*content)
    new_p = (e*(a*q*u+b*v*p)+f*(p*u+n))//content
    return new_p%new_q,new_q


def reduce_product(n, root, p, q, corrections):
    while q > root:
        z = (-p)%q
        if 2*z>q:
            z -= q
        q = abs((n-z*z)//q)
        p = z
        if corrections is not None:
            corrections.append(z)
    return root-(root-p)%q,q


@dataclass
class ApproxNumerator:
    low: int = 1
    last_low: int = 0
    high: int = 1
    last_high: int = 0
    exponent: int = 0

    def advance(self, digit, bits):
        self.low, self.last_low = digit*self.low+self.last_low,self.low
        self.high, self.last_high = digit*self.high+self.last_high,self.high
        drop = self.high.bit_length()-bits
        if drop>0:
            self.low >>= drop
            self.last_low >>= drop
            self.high = -(-self.high >> drop)
            self.last_high = -(-self.last_high >> drop)
            self.exponent += drop


def distance_interval(x, q, index, digits):
    """log(x+y sqrt(n)) - log(q)/2, using x^2-n y^2=(-1)^index q."""
    down = Context(prec=digits,rounding=ROUND_FLOOR)
    up = Context(prec=digits,rounding=ROUND_CEILING)
    norm = -q if index%2 else q
    if x.exponent > q.bit_length():
        # sqrt(X^2-norm) differs from X by at most q/X.
        lo = down.next_minus(down.ln(Decimal(2*x.low-1)))
        hi = up.next_plus(up.ln(Decimal(2*x.high+1)))
        ln2 = down.ln(Decimal(2))
        lo = down.add(lo,down.multiply(x.exponent,down.next_minus(ln2)))
        hi = up.add(hi,up.multiply(x.exponent,up.next_plus(ln2)))
    else:
        a,b = x.low << x.exponent, x.high << x.exponent
        # A truncated lower bound may dip below sqrt(norm) on a very short prefix.
        lower_root = max(0,a*a-norm)
        upper_root = b*b-norm
        lo = down.next_minus(down.ln(down.add(a, max(Decimal(0),down.next_minus(down.sqrt(Decimal(lower_root)))))))
        hi = up.next_plus(up.ln(up.add(b,up.next_plus(up.sqrt(Decimal(upper_root))))))
    logq = down.ln(Decimal(q))
    return (Fraction(down.subtract(lo,up.divide(up.next_plus(logq),2))),
            Fraction(up.subtract(hi,down.divide(down.next_minus(logq),2))))


class BabyTable:
    def __init__(self, n, budget, digits):
        self.n, self.root = n,isqrt(n)
        self.bits = digits*4 + 2*budget.bit_length() + 64
        self.digits = digits+30+len(str(budget))
        self.table = {}
        self.checkpoints = {}
        self.step = 1024
        self.small = (2*self.root).bit_length()<=64
        self.mask = (1<<64)-1
        self.returned = None
        self.stride = max(1,3*budget//4)
        p,q = self.root,1
        x = ApproxNumerator()
        for i in range(budget+1):
            if i and q==1:
                self.returned = distance_interval(x,q,i,self.digits)
                self.length = i
                return
            if i % self.step == 0:
                self.checkpoints[i] = (p,q,ApproxNumerator(**vars(x)))
            key = self.key(p,q)
            old = self.table.get(key)
            if old is None:
                self.table[key] = i
            elif isinstance(old,int):
                self.table[key] = [old,i]
            else:
                old.append(i)
            if i==self.stride:
                self.stride_state = p,q
                self.stride_distance = distance_interval(x,q,i,self.digits)
            if i==budget:
                self.end_state = p,q
                self.end_distance = distance_interval(x,q,i,self.digits)
                self.length = i
                return
            # The initial ideal (root,1) has distance zero; its first CF digit is a0.
            digit = self.root if i==0 else (self.root+p)//q
            x.advance(digit,self.bits)
            p = self.root if i==0 else digit*q-p
            q = (n-p*p)//q

    def key(self,p,q):
        return (p & self.mask)<<64 | (q & self.mask)

    def recover(self, index):
        i = index//self.step*self.step
        p,q,start = self.checkpoints[i]
        x = ApproxNumerator(**vars(start))
        while i<index:
            digit = self.root if i==0 else (self.root+p)//q
            x.advance(digit,self.bits)
            p = self.root if i==0 else digit*q-p
            q = (self.n-p*p)//q
            i+=1
        return p,q,x

    def match(self,p,q):
        found = self.table.get(self.key(p,q))
        if found is None:
            return None
        if self.small and isinstance(found,int):
            return found
        for i in ([found] if isinstance(found,int) else found):
            a,b,_ = self.recover(i)
            if (a,b)==(p,q):
                return i
        return None


@dataclass(frozen=True)
class GiantResult:
    lower_bound: int
    regulator: tuple | None
    babies: int
    giants: int
    baby_match: int | None
    navigated: bool


def close_to_identity(n, estimate, certified_floor, digits):
    """A floating estimate only chooses the starting neighborhood; acceptance uses exact bounds."""
    target = Fraction(estimate)
    if target <= 0:
        return None
    shifts = max(1,(target.numerator//target.denominator+1).bit_length())
    infra = Infrastructure(n,shifts+4*digits+2*n.bit_length().bit_length()+64)
    state = infra.first()
    scaled = target.numerator*infra.scale//target.denominator
    for j in range(shifts,-1,-1):
        if j<shifts:
            state = infra.square(state)
        state = infra.bracket(state,scaled>>j)
    # A few neighboring states tolerate drift in the proposal.
    candidates = [state]
    left=right=state
    for _ in range(8):
        left=infra.backward(left)
        right=infra.forward(right)
        candidates.extend((left,right))
    for s in candidates:
        if (s.p,s.q)==(infra.root,1):
            lo,hi = Fraction(s.lo,infra.scale),Fraction(s.hi,infra.scale)
            if 0 < lo <= hi < 2*certified_floor and hi-lo < Fraction(1,10**digits):
                return lo,hi
    return None


def replay_collision(n, babies, count, match, digits):
    """Rigorous slower recovery of the first collision distance if a numerical proposal misses."""
    precision = 4*digits+2*(count+1).bit_length()+2*n.bit_length().bit_length()+48
    infra = Infrastructure(n,precision)
    slo,shi = babies.stride_distance
    lo,hi = babies.end_distance
    lo,hi = lo+count*slo,hi+count*shi
    p,q = babies.end_state
    for _ in range(count):
        zs = []
        p,q = primitive_product(n,p,q,*babies.stride_state)
        p,q = reduce_product(n,babies.root,p,q,zs)
        u,v=1,0
        for z in zs:
            u,v = u*z+n*v,u+v*z
            g=gcd(u,v)
            u,v=u//g,v//g
        if u and v:
            a,b=infra._length_magnitude(abs(u),abs(v))
            if (u>0)!=(v>0):
                a,b=-b,-a
            lo+=Fraction(a,infra.scale)
            hi+=Fraction(b,infra.scale)
    pp,qq,x = babies.recover(match)
    if (p,q)!=(pp,qq):
        raise ArithmeticError('replayed collision changed ideal')
    blo,bhi=distance_interval(x,q,match,babies.digits) if match else (0,0)
    lo,hi=lo-bhi,hi-blo
    if not (0<lo<=hi and hi-lo<Fraction(1,10**digits)):
        raise ArithmeticError('insufficient precision in collision replay')
    return lo,hi


def giant_regulator(n, baby_steps=100_000, giant_steps=10_000, digits=60):
    if n<3 or n%4!=3 or min(baby_steps,digits)<1 or giant_steps<0:
        raise ValueError('expected squarefree N = 3 mod 4, positive baby budget/digits, and nonnegative giant budget')
    tab=BabyTable(n,baby_steps,digits+len(str(giant_steps+1))+6)
    if tab.returned:
        lo,hi=tab.returned
        if hi-lo>=Fraction(1,10**digits):
            raise ArithmeticError('insufficient precision at direct return')
        return GiantResult(-(-lo//1)-1,tab.returned,tab.length,0,0,False)
    l0=int(tab.end_distance[0])
    if giant_steps==0:
        return GiantResult(l0,None,tab.length,0,None,False)
    # In any reduction all but at most the last |z| exceed 2 sqrt(n).
    # Their individual distances are < 1. The remaining step is < b+2.
    correction=2*n.bit_length()+6
    slo,shi=tab.stride_distance
    advance=int(slo)-correction
    if advance<=0 or shi+correction>=l0:
        raise ValueError('increase baby_steps to cover every possible giant advance')
    p,q=tab.end_state
    # This optional estimate drives only the final short re-navigation.
    track=n.bit_length()<500
    root_float=sqrt(n) if track else 0
    correction_sum=0.0
    for j in range(1,giant_steps+1):
        zs=[] if track else None
        p,q=primitive_product(n,p,q,*tab.stride_state)
        p,q=reduce_product(n,tab.root,p,q,zs)
        if track:
            for z in zs:
                if z:
                    v=abs(z)
                    arg=2*min(v,root_float)*(v+root_float)/abs(v*v-n)
                    value=0.5*log1p(arg)
                    correction_sum+=value if z>0 else -value
        match=tab.match(p,q)
        if match is None:
            continue
        bound=l0+(j-1)*advance
        answer=None
        if track:
            _,_,x=tab.recover(match)
            blo,bhi=distance_interval(x,q,match,tab.digits) if match else (0,0)
            estimate=float(sum(tab.end_distance)/2) + j*float((slo+shi)/2)+correction_sum-float((blo+bhi)/2)
            answer=close_to_identity(n,estimate,bound,digits)
        navigated=answer is not None
        if answer is None:
            answer=replay_collision(n,tab,j,match,digits)
        return GiantResult(bound,answer,tab.length,j,match,navigated)
    return GiantResult(l0+giant_steps*advance,None,tab.length,giant_steps,None,False)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('number')
    ap.add_argument('--babies',type=int,default=100_000)
    ap.add_argument('--giants',type=int,default=10_000)
    ap.add_argument('--digits',type=int,default=60)
    args=ap.parse_args()
    n=int(args.number) if args.number.isdecimal() else int(Path(args.number).read_text())
    start=perf_counter()
    r=giant_regulator(n,args.babies,args.giants,args.digits)
    print('certified R >',r.lower_bound,'baby steps',r.babies,'giant steps',r.giants)
    if r.regulator:
        print('R lower',r.regulator[0])
        print('R upper',r.regulator[1])
    else:
        witness=next((a for a in (2,3,5,7,11,13) if 1<a<n and pow(a,n-1,n)!=1),None)
        if witness is not None:
            print('certified hR >',2*r.lower_bound,'using even h and Fermat witness',witness)
    print('seconds',round(perf_counter()-start,4))

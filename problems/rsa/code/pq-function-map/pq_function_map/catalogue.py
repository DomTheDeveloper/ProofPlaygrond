"""The reconstructed 100-row manifest. Exact keys represent the displayed values."""
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt, lcm
from typing import Callable

FAST = "fast"
OPEN = "no known fast inverse"
SLOW = "slow"
UNKNOWN = "unknown"


def frac(x, y):
    return Fraction(x, y)


def quadratic(s, n):
    d = isqrt(s*s - 4*n)
    return (s+d)//2, (s-d)//2


def split_decimal(c):
    # Balanced p >= q has either the same digit count as q or one more.
    return divmod(c, 10**(len(str(c))//2))


def interleave(p, q):
    return sum((((p >> i) & 1) + 2*((q >> i) & 1)) << (2*i)
               for i in range(p.bit_length()))


def deinterleave(x):
    width = (x.bit_length()+1)//2
    return tuple(sum(((x >> (2*i+j)) & 1) << i for i in range(width)) for j in (0, 1))


def unpair(c):
    s = (isqrt(8*c+1)-1)//2
    q = c - s*(s+1)//2
    return s-q, q


def reverse(x):
    return int(str(x)[::-1])


def digit_sum(x):
    return sum(map(int, str(x)))


def decimal_weave(p, q):
    left = str(p)
    return "".join(x+y for x,y in zip(left, str(q).zfill(len(left))))


def pop_pair(x):
    return x.bit_length()-1, (x & -x).bit_length()-1


def mask(p):
    return (1 << p.bit_length())-1


@dataclass(frozen=True)
class Spec:
    formula: str
    family: str
    from_N_alone: bool
    inversion: str
    evaluate: Callable
    inverse: Callable | None = None
    inverse_formula: str = ""

    def key(self, p, q):
        return self.evaluate(p*q) if self.from_N_alone else self.evaluate(p, q)


def catalogue():
    rows = []

    def observed(formula, fn, tag=UNKNOWN):
        rows.append(Spec(formula, family, False, tag, fn))

    def public(formula, fn, tag=UNKNOWN):
        rows.append(Spec(formula, family, True, tag, fn))

    def fast(formula, fn, inverse, rule):
        rows.append(Spec(formula, family, False, FAST, fn, inverse, rule))

    family = "arithmetic"
    public("N", lambda n:n, OPEN)
    observed("p+q", lambda p,q:p+q)
    observed("p-q", lambda p,q:p-q)
    fast("(s,N)", lambda p,q:(p+q,p*q), lambda z:quadratic(*z), "Q(s,N)")
    fast("(s,h)", lambda p,q:(p+q,p-q), lambda z:((z[0]+z[1])//2,(z[0]-z[1])//2), "((s+h)/2,(s-h)/2)")
    fast("(s/2,h/2)", lambda p,q:((p+q)//2,(p-q)//2), lambda z:(z[0]+z[1],z[0]-z[1]), "(u+v,u-v)")
    fast("p/q (reduced)", frac, lambda t:(t.numerator,t.denominator), "(numerator,denominator)")
    fast("q/p (reduced)", lambda p,q:frac(q,p), lambda t:(t.denominator,t.numerator), "(denominator,numerator)")
    observed("p^2 q", lambda p,q:p*p*q, OPEN)
    observed("p q^2", lambda p,q:p*q*q, OPEN)
    observed("p^2+q^2", lambda p,q:p*p+q*q)
    observed("p^3+q^3", lambda p,q:p**3+q**3, OPEN)
    observed("p^2-q^2", lambda p,q:p*p-q*q)
    observed("p^3-q^3", lambda p,q:p**3-q**3, OPEN)
    observed("N s", lambda p,q:p*q*(p+q), OPEN)
    observed("N h", lambda p,q:p*q*(p-q), OPEN)
    public("N^2", lambda n:n*n, OPEN)
    fast("(p^2,q^2)", lambda p,q:(p*p,q*q), lambda z:(isqrt(z[0]),isqrt(z[1])), "(isqrt(u),isqrt(v))")
    fast("(s,p^2+q^2)", lambda p,q:(p+q,p*p+q*q), lambda z:quadratic(z[0],(z[0]**2-z[1])//2), "Q(s,(s^2-v)/2)")
    fast("(h,N)", lambda p,q:(p-q,p*q), lambda z:quadratic(isqrt(z[0]**2+4*z[1]),z[1]), "Q(isqrt(h^2+4N),N)")
    fast("h/s (reduced)", lambda p,q:frac(p-q,p+q), lambda z:(z.denominator+z.numerator,z.denominator-z.numerator), "(den+num,den-num)")
    fast("2^p+2^q", lambda p,q:(1<<p)+(1<<q), pop_pair, "(highest set-bit index,lowest set-bit index)")
    fast("p^2+q", lambda p,q:p*p+q, lambda z:(isqrt(z),z-isqrt(z)**2), "(isqrt(z),z-isqrt(z)^2)")
    fast("q^2+p", lambda p,q:q*q+p, lambda z:(z-isqrt(z)**2,isqrt(z)), "(z-isqrt(z)^2,isqrt(z))")
    fast("Cantor(p,q)", lambda p,q:(p+q)*(p+q+1)//2+q, unpair, "s=(isqrt(8c+1)-1)//2; q=c-s(s+1)/2; p=s-q")
    fast("(p,q)", lambda p,q:(p,q), lambda z:z, "(u,v)")
    observed("p^3 q", lambda p,q:p**3*q, SLOW)

    family = "roots"
    # Fixed-degree exact positive radicals are compared by their radicands.
    public("sqrt(N)", lambda n:n, OPEN)
    public("isqrt(N)", isqrt)
    public("ceil(sqrt(N))", lambda n:isqrt(n-1)+1)
    public("floor(N^(1/4))", lambda n:isqrt(isqrt(n)))
    public("cuberoot(N)", lambda n:n, OPEN)
    observed("p sqrt(q)", lambda p,q:p*p*q, OPEN)
    observed("q sqrt(p)", lambda p,q:q*q*p, OPEN)
    observed("sqrt(p^2+q^2)", lambda p,q:p*p+q*q)
    observed("floor(p/sqrt(q))", lambda p,q:isqrt(p*p//q))
    observed("floor(q/sqrt(p))", lambda p,q:isqrt(q*q//p))
    observed("isqrt(p)+isqrt(q)", lambda p,q:isqrt(p)+isqrt(q))
    observed("isqrt(p)-isqrt(q)", lambda p,q:isqrt(p)-isqrt(q))

    family = "modular"
    observed("p mod q", lambda p,q:p%q)
    observed("q mod p", lambda p,q:q%p)
    observed("p^(-1) mod q", lambda p,q:pow(p,-1,q))
    observed("q^(-1) mod p", lambda p,q:pow(q,-1,p))
    observed("2^p mod q", lambda p,q:pow(2,p,q))
    observed("2^q mod p", lambda p,q:pow(2,q,p))
    public("2^N mod N", lambda n:pow(2,n,n))
    public("3^N mod N", lambda n:pow(3,n,n))
    public("N mod 256", lambda n:n%256)
    observed("s mod 256", lambda p,q:(p+q)%256)
    public("N mod 9", lambda n:n%9)
    observed("Legendre(p/q)", lambda p,q:1 if pow(p,(q-1)//2,q)==1 else -1)
    observed("p^2 mod q", lambda p,q:p*p%q)
    observed("q^2 mod p", lambda p,q:q*q%p)

    family = "bitwise"
    observed("p XOR q", lambda p,q:p^q)
    observed("p AND q", lambda p,q:p&q)
    observed("p OR q", lambda p,q:p|q)
    observed("NOR(p,q)", lambda p,q:mask(p)^(p|q))
    observed("NAND(p,q)", lambda p,q:mask(p)^(p&q))
    observed("XNOR(p,q)", lambda p,q:mask(p)^(p^q))
    observed("popcount(p)", lambda p,q:p.bit_count())
    observed("popcount(q)", lambda p,q:q.bit_count())
    public("popcount(N)", int.bit_count)
    observed("popcount(h)", lambda p,q:(p-q).bit_count())
    observed("popcount(p XOR q)", lambda p,q:(p^q).bit_count())
    observed("popcount(p AND q)", lambda p,q:(p&q).bit_count())
    fast("bit-interleave(p,q)", interleave, deinterleave, "deinterleave even bit positions into p and odd positions into q")
    public("Gray(N)", lambda n:n^(n>>1), OPEN)
    public("bitlength(N)", int.bit_length)
    observed("(p XOR q,p AND q)", lambda p,q:(p^q,p&q))
    fast("(p XOR q,p)", lambda p,q:(p^q,p), lambda z:(z[1],z[0]^z[1]), "(v,u XOR v)")
    observed("lowbit(h)", lambda p,q:(p-q)&-(p-q))

    family = "digits/concatenation"
    fast("p||q", lambda p,q:int(str(p)+str(q)), split_decimal, "divmod(C,10^floor(d/2))")
    fast("q||p", lambda p,q:int(str(q)+str(p)), lambda c:divmod(c,10**((len(str(c))+1)//2))[::-1], "divmod(C,10^ceil(d/2)), reverse the pair")
    public("reverse(N)", reverse, OPEN)
    fast("(reverse(p),reverse(q))", lambda p,q:(reverse(p),reverse(q)), lambda z:(reverse(z[0]),reverse(z[1])), "(reverse(u),reverse(v))")
    fast("decimal weave(p,q)", decimal_weave, lambda z:(int(z[::2]),int(z[1::2])), "take odd and even character positions, then parse in base ten")
    observed("round(p/q,6)", lambda p,q:round(frac(p,q)*10**6))
    public("digitsum(N)", digit_sum)
    observed("digitsum(p)+digitsum(q)", lambda p,q:digit_sum(p)+digit_sum(q))
    observed("digitsum(p)-digitsum(q)", lambda p,q:digit_sum(p)-digit_sum(q))
    observed("decimal lengths(p,q)", lambda p,q:(len(str(p)),len(str(q))))
    observed("final digits(p,q)", lambda p,q:(p%10,q%10))
    public("first three digits(N)", lambda n:int(str(n)[:3]))
    observed("digitsum(p||q) mod 9", lambda p,q:(digit_sum(p)+digit_sum(q))%9)
    observed("reverse(p)+reverse(q)", lambda p,q:reverse(p)+reverse(q))

    family = "number theory"
    observed("phi(N)", lambda p,q:(p-1)*(q-1))
    observed("sigma(N)", lambda p,q:(p+1)*(q+1))
    observed("lambda(N)", lambda p,q:lcm(p-1,q-1))
    observed("gcd(p-1,q-1)", lambda p,q:gcd(p-1,q-1))
    observed("gcd(p+1,q+1)", lambda p,q:gcd(p+1,q+1))
    observed("gcd(p-1,q+1)", lambda p,q:gcd(p-1,q+1))
    observed("gcd(p+1,q-1)", lambda p,q:gcd(p+1,q-1))
    observed("lcm(p+1,q+1)", lambda p,q:lcm(p+1,q+1))
    public("omega(N)", lambda n:2)
    public("mu(N)", lambda n:1)
    public("tau(N)", lambda n:4)
    fast("(phi(N),N)", lambda p,q:((p-1)*(q-1),p*q), lambda z:quadratic(z[1]+1-z[0],z[1]), "Q(N+1-u,N)")
    fast("(sigma(N),N)", lambda p,q:((p+1)*(q+1),p*q), lambda z:quadratic(z[0]-z[1]-1,z[1]), "Q(u-N-1,N)")
    fast("(phi(N),sigma(N))", lambda p,q:((p-1)*(q-1),(p+1)*(q+1)), lambda z:quadratic((z[1]-z[0])//2,(z[0]+z[1])//2-1), "Q((v-u)/2,(u+v)/2-1)")
    observed("sigma_2(N)", lambda p,q:(p*p+1)*(q*q+1), OPEN)
    assert len(rows) == len({row.formula for row in rows}) == 100
    return rows

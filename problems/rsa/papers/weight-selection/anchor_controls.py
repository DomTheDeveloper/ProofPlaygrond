"""Replay public rounded-weight hits and same-weight misses with certified prime factors."""
from dataclasses import dataclass
from math import gcd, isqrt

from weight_search import anchor_parameters, anchored


@dataclass(frozen=True)
class Control:
    bits: int
    t: int
    q_witness: int
    r_coefficient: int
    r_witness: int
    b_index: int
    p_witness_two: int
    p_witness_r: int
    other_t: int
    other_q_witness: int


CONTROLS = (
    Control(4096, 199, 3, 711, 5, 399, 3, 2, 1260, 5),
    Control(8192, 584, 3, 13, 3, 1513, 3, 2, 1109, 3),
)


def proth_prime(n, witness):
    two_part = (n-1) & (1-n)
    return n > 2 and two_part > isqrt(n) and pow(witness, (n-1)//2, n) == n-1


def pocklington_prime(n, r, witness_two, witness_r):
    """Here r is an independently certified odd prime dividing n-1."""
    two_part = (n-1) & (1-n)
    known = two_part*r
    if known <= isqrt(n) or (n-1) % known:
        return False
    for prime_factor, witness in ((2, witness_two), (r, witness_r)):
        if pow(witness, n-1, n) != 1:
            return False
        if gcd(pow(witness, (n-1)//prime_factor, n)-1, n) != 1:
            return False
    return True


def factors(control):
    k = control.bits
    scale = k//4096
    center = 3 << (k//2-2)
    rank = (center.bit_length()-1)//3
    a = 1 << rank
    u = center//a + (control.t << (580*scale))
    alternate_u = center//a + (control.other_t << (580*scale))
    q = a*u+1
    other_q = a*alternate_u+1
    r = (control.r_coefficient << (500*scale))+1
    target_b = (11*a)//8 + (517 << (rank-16))
    first_odd = (target_b//r) | 1
    b = (first_odd + 2*control.b_index)*r
    p = b*u+1
    if not (proth_prime(q,control.q_witness) and proth_prime(other_q,control.other_q_witness)
            and proth_prime(r, control.r_witness)
            and pocklington_prime(p,r,control.p_witness_two,control.p_witness_r)):
        raise ArithmeticError("prime certificate failed")
    if gcd(a,b) != 1 or not 5*a <= 4*b <= 6*a:
        raise ArithmeticError("constructed ratio is outside the specified primitive interval")
    return center, a, b, p, q, other_q


def main():
    for fixture in CONTROLS:
        center, a, b, p, q, other_q = factors(fixture)
        for expected, candidate in ((True,q), (False,other_q)):
            n = p*candidate
            if n.bit_length() != fixture.bits or anchor_parameters(n) != (center,a,b):
                raise ArithmeticError("the public rounding rule recovered the wrong label")
            if (anchored(n) != ((p,candidate) if expected else None)):
                raise ArithmeticError("public solver gave an unexpected result")
            x = 1+isqrt(4*a*b*n-1)
            d2 = x*x-4*a*b*n
            if (isqrt(d2)**2 == d2) != expected or gcd(a*b,n) != 1:
                raise ArithmeticError("independent square or initial gcd check disagrees")
            fermat_increments = (p+candidate)//2 - (isqrt(n-1)+1)
            print(f"bits={fixture.bits} p_bits={p.bit_length()} q_bits={candidate.bit_length()} "
                  f"A_exponent={a.bit_length()-1} b_bits={b.bit_length()} "
                  f"multiplier_bits={(a*b).bit_length()} positive={expected} "
                  f"primitive_ratio={gcd(a,b)==1} returned_pair={expected} "
                  f"fermat_increment_bits={fermat_increments.bit_length()}")


if __name__ == "__main__":
    main()

"""Replay two full-family rational-selector hits and same-label misses with prime certificates."""
from dataclasses import dataclass
from math import gcd, isqrt
from fraction_selector import cube_root, select


@dataclass(frozen=True)
class Fixture:
    bits: int
    q_index: int
    q_witness: int
    other_index: int
    other_witness: int
    r_coefficient: int
    r_witness: int
    b_index: int
    p_witness_two: int
    p_witness_r: int


CASES = (
    Fixture(4096,199,3,1260,5,177,7,30,3,2),
    Fixture(8192,584,3,1109,3,267,5,1101,23,2),
)


def two_part(t):
    return t & -t


def proth(n, witness):
    return n>2 and n%2==1 and two_part(n-1)>isqrt(n) and pow(witness,(n-1)//2,n)==n-1


def pocklington(n, r, w2, wr):
    known=two_part(n-1)*r
    if (n-1)%known or known<=isqrt(n):
        return False
    for prime,witness in ((2,w2),(r,wr)):
        if pow(witness,n-1,n)!=1 or gcd(pow(witness,(n-1)//prime,n)-1,n)!=1:
            return False
    return True


def replay(case):
    k=case.bits
    multiple=k//4096
    Q=3 << (k//2-2)
    cap=isqrt(cube_root(Q))
    rank=cap.bit_length()-1
    a=1<<rank
    shift=(Q.bit_length()-1)//3+580*multiple
    q=Q+(case.q_index<<shift)+1
    other_q=Q+(case.other_index<<shift)+1
    r=(case.r_coefficient<<(150*multiple))+1
    if not (proth(q,case.q_witness) and proth(other_q,case.other_witness) and proth(r,case.r_witness)):
        raise ArithmeticError("a Proth certificate failed")
    mid=11*a//8+(517 << (rank-16))
    b=r*((mid//r | 1)+2*case.b_index)
    p=b*((q-1)//a)+1
    if not pocklington(p,r,case.p_witness_two,case.p_witness_r):
        raise ArithmeticError("the Pocklington certificate failed")
    if not (cap//2<a<=cap and gcd(a,b)==1 and 5*a<=4*b<=6*a and p==b*q//a):
        raise ArithmeticError("the positive pair violates the advertised prime windows")
    W=Q//(32*cap*cap)
    H=isqrt(Q//cap)
    for factor,expected in ((q,True),(other_q,False)):
        n=p*factor
        if n.bit_length()!=k or not Q<factor<=Q+W:
            raise ArithmeticError("the bit width or smaller factor window is wrong")
        public=select(n)
        in_prime_window=b*factor//a<=p<b*factor//a+H
        if in_prime_window!=expected or (public['a'],public['b'])!=(a,b):
            raise ArithmeticError("the prime window or public label disagrees")
        if public['factors']!=([factor,p] if expected else None):
            raise ArithmeticError("the product-only search returned an unexpected result")
        residual=public['residual']
        if (isqrt(residual)**2==residual)!=expected or gcd(a*b,n)!=1:
            raise ArithmeticError("the first-square or gcd control failed")
        fermat_steps=(p+factor)//2-(1+isqrt(n-1))
        print(f"bits={k} a_bits={a.bit_length()} b_bits={b.bit_length()} "
              f"multiplier_bits={(a*b).bit_length()} in_family={expected} "
              f"hit={public['factors'] is not None} fermat_steps_bits={fermat_steps.bit_length()}")


if __name__ == "__main__":
    for item in CASES:
        replay(item)

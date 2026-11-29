"""What an exact quadratic-character moment says about divisibility."""
import argparse
from dataclasses import dataclass
from math import factorial, isqrt

from fast_eval import get_moment_function, kronecker, plan


def odd_count(a, b):
    """Number of odd integers in [a,b)."""
    return b//2 - a//2


def missing_parity(a, b, signed_count):
    return (odd_count(a, b)-signed_count) & 1


@dataclass(frozen=True)
class Probe:
    p: int
    q: int
    queries: int
    indices_queried: int


def factor_with_parity(n, zeroth_moment):
    """Inputs are an odd product of two distinct primes and an exact S0(a,b) for chi_(4N)."""
    if n < 15 or n % 2 == 0 or isqrt(n)**2 == n:
        raise ValueError('expected an odd product of two distinct primes')
    calls = indices = 0
    def marked(a, b):
        nonlocal calls, indices
        calls += 1
        indices += b-a
        return missing_parity(a, b, zeroth_moment(a, b))

    stop = isqrt(n)+1
    a = 2
    while a < stop:
        b = min(2*a, stop)
        if marked(a,b):
            while b-a > 1:
                center = (a+b)//2
                if marked(a, center):
                    b = center
                else:
                    a = center
            if a <= 1 or n % a:
                raise ArithmeticError('parity answers imply a nondivisor')
            return Probe(a, n//a, calls, indices)
        a = b
    raise ArithmeticError('no prime divisor isolated: check input promise and oracle')


def fixed_blocks(D, accuracy=0):
    """Enumerate exactly the blocks passed to moments by the original evaluator.
    For directly evaluated prefixes or tails yield single indices with degree zero.
    """
    M, degree, shrink = plan(D, accuracy)
    a = 1
    while a <= M:
        step = min(a//(4*shrink*degree), (M+1-a)//degree)
        if step <= 1:
            b = a + (1 if step == 0 else degree)
            for i in range(a,b):
                yield i, i+1, 0
        else:
            b = a + step*degree
            yield a, b, degree
        a = b


def ones_in_prefix(length, bit):
    mask = 1 << bit
    return length//(2*mask)*mask + max(0, length%(2*mask)-mask)


def residue_from_moments(a, b, moments):
    """When exactly one odd nonunit is present, recover it modulo a power of two."""
    degree = len(moments)-1
    if degree < 1 or missing_parity(a, b, moments[0]) != 1:
        raise ValueError('expected positive degree and an odd number of nonunits')
    modulus = 1 << degree.bit_length()
    count = odd_count(a,b)
    offset_parity = (1-a) & 1
    # Coefficients of the falling factorial in monomial order.
    row = [1]
    residue = 0
    for d in range(1, degree+1):
        product = [0]*(d+1)
        for j, coefficient in enumerate(row):
            product[j] -= (d-1)*coefficient
            product[j+1] += coefficient
        row = product
        if d & (d-1):
            continue
        bit = d.bit_length()-1
        signed, remainder = divmod(sum(c*m for c,m in zip(row, moments)), factorial(d))
        if remainder:
            raise ArithmeticError('inconsistent monomial moments')
        expected = (count*offset_parity if bit == 0 else ones_in_prefix(count,bit-1))
        residue |= ((expected-signed) & 1) << bit
    return (a+residue) % modulus, modulus


def first_fixed_block(n):
    """Return the first marked complete scheduled block below sqrt(N), if present."""
    D = 4*n
    moments, _ = get_moment_function(D, False)
    stop = isqrt(n)+1
    for a,b,degree in fixed_blocks(D):
        if b > stop:
            return None
        if degree:
            signed = moments(a,b,0)[0]
        else:
            signed = kronecker(D,a)
        if not missing_parity(a,b,signed):
            continue
        # Before the first nonunit, all odd entries are coprime. A nonsingleton
        # scheduled block has b < 2a, so this first block contains p alone.
        if not degree:
            return a,b,0,a,0
        values = moments(a,b,degree)
        residue, modulus = residue_from_moments(a,b,values)
        return a,b,degree,residue,modulus
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int)
    parser.add_argument('--fixed',action='store_true')
    args = parser.parse_args()
    if args.fixed:
        if args.n % 4 != 3:
            parser.error('the original 4N fundamental-discriminant schedule requires N = 3 mod 4')
        print('a, exclusive b, degree, residue, modulus (zero for a singleton):', first_fixed_block(args.n))
    else:
        moments, _ = get_moment_function(4*args.n, False)
        print(factor_with_parity(args.n, lambda a,b: moments(a,b,0)[0]))

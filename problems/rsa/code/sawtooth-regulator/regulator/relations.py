"""Bounded search for a certified multiple of the positive Pell-unit logarithm.

A single prime between B and B^2 may remain in a norm; two matching
leftovers give one relation over the small prime base.
"""
from dataclasses import dataclass
from math import gcd, isqrt
from sympy import primerange, sqrt_mod
from unit_relation import eliminate, interval_for_relation


@dataclass
class SearchStats:
    tested: int = 0
    smooth: int = 0
    one_large: int = 0
    paired: int = 0
    small_rows: int = 0
    min_residual_bits: int | None = None


@dataclass
class Certificate:
    interval: object
    coefficients: dict
    stats: SearchStats


def factor_base(d, bound):
    roots = []
    for prime in primerange(3,bound+1):
        if d%prime == 0:
            continue
        root = sqrt_mod(d,prime)
        if root is not None:
            roots.append((prime,int(root)))
    return roots


def sift(d, bound, span, roots, stats, single_large, segment_size):
    """Yield an x and its remaining cofactor above the factor-base bound."""
    first = isqrt(d)+1
    # In the nonmaximal order Z[sqrt(d)] with d = 1 mod 4, use only odd
    # norms so that the denominators of the unit are odd at the conductor 2.
    stride = 2 if d%4 == 1 else 1
    if stride == 2 and first%2:
        first += 1
    candidates = max(0,(isqrt(d)+span-first)//stride+1)
    cutoff = bound*bound if single_large else 1
    progressions = [(ell,r,1 if stride==1 else (ell+1)//2) for ell,r in roots]
    for base in range(0,candidates,segment_size):
        start = first+stride*base
        length = min(segment_size,candidates-base)
        remainders = [(start+stride*j)**2-d for j in range(length)]
        if stride == 1:
            for j,v in enumerate(remainders):
                remainders[j] = v >> ((v & -v).bit_length()-1)
        for ell, root, inv_stride in progressions:
            for r in (root,-root):
                offset = (r-start)*inv_stride % ell
                for j in range(offset,length,ell):
                    value = remainders[j]//ell
                    while value%ell == 0:
                        value //= ell
                    remainders[j] = value
        stats.tested += length
        least = min(remainders).bit_length()
        if stats.min_residual_bits is None or least < stats.min_residual_bits:
            stats.min_residual_bits = least
        for j,remainder in enumerate(remainders):
            if remainder > cutoff:
                continue
            x = start+stride*j
            if gcd(x,d) != 1:
                continue
            if remainder == 1:
                stats.smooth += 1
            else:
                # No prime <= B can divide the remainder for gcd(x,d)=1.
                # A composite made of primes > B would exceed B^2.
                stats.one_large += 1
            yield x,remainder


def small_vector(d,x,leftover,roots):
    norm = (x*x-d)//leftover
    norm >>= (norm & -norm).bit_length()-1
    vector = {}
    for ell,root in roots:
        if norm==1:
            break
        exponent = 0
        while norm%ell == 0:
            norm //= ell
            exponent += 1
        if exponent:
            vector[ell] = exponent if x%ell == root else -exponent
    if norm != 1:
        raise ArithmeticError('incomplete factor-base row')
    return vector


def rows(d, bound, span, roots, stats, single_large, segment_size):
    pending = {}
    for x,leftover in sift(d,bound,span,roots,stats,single_large,segment_size):
        if leftover == 1:
            yield small_vector(d,x,1,roots),{x:1}
            continue
        if leftover not in pending:
            pending[leftover] = (x,None)
            continue
        y,base_vector = pending[leftover]
        if base_vector is None:
            base_vector = small_vector(d,y,leftover,roots)
            pending[leftover] = (y,base_vector)
        # Same root = subtract. Opposite roots = add.
        if (x-y)%leftover == 0:
            sign = -1
        elif (x+y)%leftover == 0:
            sign = 1
        else:
            raise ArithmeticError('unexpected roots of the unfactored cofactor')
        vector = eliminate(small_vector(d,x,leftover,roots),base_vector,1,sign)
        stats.paired += 1
        yield vector,{x:1,y:sign}


def dependences(row_stream, stats):
    basis = {}
    for vector,coefficients in row_stream:
        stats.small_rows += 1
        while vector:
            pivot = max(vector)
            if pivot not in basis:
                basis[pivot] = vector,coefficients
                break
            old,old_coefficients = basis[pivot]
            g = gcd(old[pivot],vector[pivot])
            a,b = old[pivot]//g,-vector[pivot]//g
            vector = eliminate(vector,old,a,b)
            coefficients = eliminate(coefficients,old_coefficients,a,b)
            content = gcd(*coefficients.values())
            if content>1:
                vector = {k:v//content for k,v in vector.items()}
                coefficients = {k:v//content for k,v in coefficients.items()}
        if not vector and coefficients:
            yield coefficients


def verify_unit(d, coefficients, bound):
    """Refactor each norm and independently check all signed prime valuations."""
    base = list(primerange(3,bound+1))
    balances = {}
    for x,c in coefficients.items():
        norm = x*x-d
        if norm <= 0 or x<=0 or gcd(x,d)!=1 or not isinstance(c,int):
            raise ValueError('invalid term in the unit certificate')
        if d%4==1 and norm%2==0:
            raise ValueError('noninvertible denominator at the conductor')
        norm >>= (norm & -norm).bit_length()-1
        for ell in base:
            if norm==1:
                break
            e = 0
            while norm%ell == 0:
                norm //= ell
                e += 1
            if e:
                root = x%ell
                balances[ell] = balances.get(ell,0) + (e*c if root < ell-root else -e*c)
        if norm>1:
            # Every prime <= B has been trial-divided. At most B^2
            # therefore implies the leftover is prime.
            if norm>bound*bound:
                raise ValueError('uncertified leftover in unit relation')
            root = x%norm
            balances[norm] = balances.get(norm,0) + (c if root < norm-root else -c)
    if any(balances.values()):
        raise ValueError('signed valuations did not cancel')


def search(d, bound, span, *, single_large=True, segment_size=32768):
    if d<=1 or isqrt(d)**2==d or d%2==0 or bound<3 or span<1 or segment_size<1:
        raise ValueError('expected an odd positive nonsquare and positive sieve parameters')
    stats = SearchStats()
    roots = factor_base(d,bound)
    stream = rows(d,bound,span,roots,stats,single_large,segment_size)
    for coefficients in dependences(stream,stats):
        verify_unit(d,coefficients,bound)
        interval = interval_for_relation(d,coefficients)
        if interval.lower > 0.5:
            return Certificate(interval,coefficients,stats),stats
    return None,stats

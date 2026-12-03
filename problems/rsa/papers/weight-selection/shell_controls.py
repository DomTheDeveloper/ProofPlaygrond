"""Reproduce certified large semiprime hits and misses for the product-only shell rule."""
from dataclasses import dataclass
from decimal import Decimal, localcontext
from math import gcd, isqrt
from weight_search import checkpoint, shell, shell_weight


@dataclass(frozen=True)
class Fixture:
    name: str
    q: int
    p: int
    witnesses: tuple[int, int]
    hit: bool
    offset: int | None


def paired(name, power, numerator, denominator, offset, witnesses, hit, checkpoint_offset):
    """Select K near 4F/5 + (numerator/denominator)*sqrt(F), F=2^power."""
    f = 1 << power
    k = 4*f//5 + numerator*(1 << (power//2))//denominator + offset
    return Fixture(name, k*f+1, (k+2)*f+1, witnesses, hit, checkpoint_offset)


def fixtures():
    yield paired("center", 1024, 0, 1, 754228, (3,5), True, 0)
    yield paired("inside", 1024, 9, 4, 255898, (3,7), True, 0)
    yield paired("outside", 1024, 23, 10, 551893, (3,5), False, 1)
    yield paired("center-8192", 2048, 0, 1, 643156, (3,5), True, 0)
    # The earlier factor-sum control has a substantially wider gap.
    q, p = ((3 << 2046)+(k << 1025)+1 for k in (1208,1643))
    yield Fixture("wide",q,p,(3,3),False,None)


def certify_prime(z, witness):
    """A prime divisor of z must contain the entire 2-part of z-1 in its predecessor."""
    two_part = (z-1) & (1-z)
    if not (z>2 and z%2==1 and two_part > isqrt(z) and pow(witness,(z-1)//2,z)==z-1):
        raise ArithmeticError("Proth primality certificate failed")


def normalized_gap(q, p):
    # Rationalize the numerator before rounding, including very near the center.
    gap = p-q
    with localcontext() as ctx:
        ctx.prec = 22
        return Decimal(gap**2-5*q) / ((Decimal(gap)+Decimal(5*q).sqrt())*Decimal(q).sqrt().sqrt())


def minimum_weight(q, p):
    """Post-hoc minimum under the adjacent-strip hypotheses; uses the certified factors."""
    n, gap, total = p*q, p-q, p+q
    if total <= isqrt(4*n-1)+1:
        raise ValueError("the unweighted first checkpoint already succeeds")
    center = q*gap+total
    radius = isqrt(4*n*(gap+1)-1)
    denom = gap**2
    first = max(1,(center-radius+denom-1)//denom)
    if not (first*gap <= q and abs(denom*first-center) <= radius and
            first*(first+1) < q):
        raise ValueError("adjacent-strip conditions outside their verified range")
    # At smaller products b<=a cannot rescue a failed unweighted hit. For b>a
    # we must have a<first, ap<=(a+1)q and b>=a+1, which only widens the gap.
    return first*(first+1)


def replay(case):
    q, p = case.q, case.p
    n = q*p
    for z, witness in zip((q,p), case.witnesses):
        certify_prime(z, witness)
    # The solver call takes only the product. The known factors now verify its response.
    hit = shell(n)
    if hit != ((p,q) if case.hit else None):
        raise ArithmeticError(f"incorrect shell result on {case.name}")
    a = isqrt(isqrt(n//25))
    m = shell_weight(n)
    if m != a*(a+1) or gcd(m,n) != 1:
        raise ArithmeticError("incorrect public multiplier or trivial multiplier gcd")
    first = isqrt(4*m*n-1)+1
    offset = a*p+(a+1)*q-first
    if case.offset is not None and offset != case.offset:
        raise ArithmeticError("incorrect designated checkpoint offset")
    if case.offset is None and offset <= 1:
        raise ArithmeticError("wide control is not outside the short window")
    if any(checkpoint(n, small) is not None for small in (1,2)):
        raise ArithmeticError("small first-checkpoint control unexpectedly split the product")
    if case.offset is not None and p+q != isqrt(4*n-1)+2:
        raise ArithmeticError("expected the unweighted target at offset one")
    comparison = ""
    if case.offset is not None:
        optimal = minimum_weight(q,p)
        delta = m-optimal
        remaining = optimal.bit_length()-abs(delta).bit_length()-1 if delta else None
        if case.hit and delta<0:
            raise ArithmeticError("a split occurred below the certified minimum")
        comparison = (f" selected_minus_min_sign={(delta>0)-(delta<0)}"
                      f" rel_error_below_2_minus={remaining}" if delta else " selected_is_min=True")
    offset_text = str(offset) if offset.bit_length()<20 else f"{offset.bit_length()}-bit"
    print(f"{case.name}: N_bits={n.bit_length()} q_bits={q.bit_length()} p_bits={p.bit_length()} "
          f"weight_bits={m.bit_length()} gap_bits={(p-q).bit_length()} "
          f"t={normalized_gap(q,p):.9g} designated_offset={offset_text} hit={hit is not None}{comparison}")


if __name__ == "__main__":
    for item in fixtures():
        replay(item)

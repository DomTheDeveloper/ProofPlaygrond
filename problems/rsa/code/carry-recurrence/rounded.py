"""Exact one-dimensional rounded carry rules; all inputs to the search are public."""
from fractions import Fraction
from itertools import combinations
from math import floor

from flint import fmpz_poly
from solver import factor_lift, radix_digits


def representatives(bits):
    # The public feature is x=1+incoming carry in [1,bits+1].
    # Include both the cells and the equality points so tie handling is exact.
    cuts = sorted({Fraction(2*y-1, 2*x) for y in range(bits+2) for x in range(1,bits+2)})
    yield cuts[0]-1
    for left, right in zip(cuts,cuts[1:]):
        yield left
        yield (left+right)/2
    yield cuts[-1]
    yield cuts[-1]+1


def rounded_candidates(n, budget):
    if n < 3 or n % 2 == 0 or budget < 0:
        raise ValueError("expected an odd n >= 3 and a nonnegative error budget")
    bits = n.bit_length()
    for w in representatives(bits):
        stack = [((), budget)]
        while stack:
            prefix, remaining = stack.pop()
            i = len(prefix)
            if i == bits:
                yield prefix
                continue
            prev = prefix[-1] if prefix else 0
            predicted = floor(w*(1+prev) + Fraction(1,2))
            bit = n>>i & 1
            lo = max(0,(prev-bit+1)//2)
            hi = (min(i+1,bits-i)+prev-bit)//2
            if i+1 == bits:
                hi = min(hi,0)
            if remaining:
                stack.extend((prefix+(value,),remaining-int(value!=predicted))
                             for value in range(hi,lo-1,-1))
            elif lo <= predicted <= hi:
                stack.append((prefix+(predicted,),0))


def rounded_search(n,budget):
    if n < 4:
        return None
    if n % 2 == 0:
        return 2
    digits = fmpz_poly(radix_digits(n,2))
    two_minus_x = fmpz_poly([2,-1])
    for prefix in rounded_candidates(n,budget):
        factor = factor_lift(n,2,digits+two_minus_x*fmpz_poly(list(prefix)))
        if factor is not None:
            return factor
    return None


def admits_rule(trace,budget):
    # Independent oracle from the intersection of half-open intervals in the real line.
    for discard in combinations(range(len(trace)), min(budget,len(trace))):
        lower, upper = [], []
        for i,y in enumerate(trace):
            if i in discard:
                continue
            x = 1 + (trace[i-1] if i else 0)
            lower.append(Fraction(2*y-1,2*x))
            upper.append(Fraction(2*y+1,2*x))
        if not lower or max(lower)<min(upper):
            return True
    return False


if __name__ == "__main__":
    from experiments import raw_possible
    cases = 0
    for n in range(5,80,2):
        all_traces = tuple(raw_possible(n))
        for budget in (0,1):
            expected = {w for w in all_traces if admits_rule(w,budget)}
            assert set(rounded_candidates(n,budget)) == expected,(n,budget)
            cases += 1
    print(f"Verified {cases} complete rounded transcript comparisons.")
    print({n:rounded_search(n,1) for n in (143,221,437,667,1591,2501)})

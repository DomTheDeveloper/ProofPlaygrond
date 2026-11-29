"""Prove class-number divisibility by excluding principality of split-ideal powers."""
from math import gcd, isqrt, lcm
from sympy import factorint, primerange, sqrt_mod
from giant_regulator import BabyTable, primitive_product, reduce_product


def multiply(n, root, a, b):
    p, q = primitive_product(n, *a, *b)
    return reduce_product(n, root, p, q, None)


def ideal_power(n, root, base, exponent):
    result = (root, 1)
    while exponent:
        if exponent & 1:
            result = multiply(n, root, result, base)
        exponent >>= 1
        if exponent:
            base = multiply(n, root, base, base)
    return result


class PrincipalTest:
    """A full turn of known length meets the baby arc exactly on the principal cycle."""
    def __init__(self, n, regulator):
        self.n, self.root = n, isqrt(n)
        budget = min(450_000, max(3_000, isqrt(int(regulator[1])) + 1))
        self.tab = BabyTable(n, budget, 32)
        if self.tab.returned:
            self.limit = 0
            return
        correction = 2*n.bit_length() + 6
        stride_lo, stride_hi = self.tab.stride_distance
        advance = int(stride_lo) - correction
        if advance <= 0 or stride_hi + correction >= self.tab.end_distance[0]:
            raise ArithmeticError('insufficient baby coverage for a class-group test')
        self.limit = 1 + int(regulator[1] // advance)

    def test(self, state):
        for j in range(self.limit + 1):
            if self.tab.match(*state) is not None:
                return True, j
            if j < self.limit:
                state = multiply(self.n, self.root, state, self.tab.stride_state)
        return False, self.limit


def refine_candidates(n, regulator, candidates, estimate, *, prime_limit=53, giant_budget=2_000_000):
    """Remove any candidate dividing an exponent whose ideal power is provably nonprincipal."""
    candidates = list(candidates)
    trials = []
    if not 1 < len(candidates) <= 512 or candidates[-1] > 250_000:
        return candidates, trials
    # Avoid building a table when the worst-case cost of the first test is already out of budget.
    if regulator[1] > 2*450_000*(giant_budget+1):
        return candidates, trials
    test = PrincipalTest(n, regulator)
    proposal = min(candidates, key=lambda h: abs(h-estimate))
    for prime, valuation in sorted(factorint(proposal).items(), reverse=True):
        for power in range(valuation, 0, -1):
            divisor = int(prime**power)
            excluded = [h for h in candidates if h % divisor]
            if not excluded:
                break
            exponent = lcm(*excluded)
            for ell in primerange(3, prime_limit+1):
                if giant_budget < test.limit:
                    return candidates, trials
                if gcd(n,ell) > 1 or pow(n % ell,(ell-1)//2,ell)!=1:
                    continue
                p = int(sqrt_mod(n % ell,ell))
                state = reduce_product(n, test.root, p, ell, None)
                target = ideal_power(n, test.root, state, exponent)
                principal, jumps = test.test(target)
                giant_budget -= jumps
                trials.append(dict(prime_ideal_norm=ell,exponent=str(exponent),principal=principal,
                                   giant_steps=jumps,proposed_divisor=divisor))
                if not principal:
                    candidates = [h for h in candidates if h%divisor == 0]
                    break
            if len(candidates)==1 or all(h%divisor==0 for h in candidates):
                break
        if len(candidates)==1:
            break
    return candidates, trials

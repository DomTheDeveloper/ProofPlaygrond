"""Count which RSA-2048 half-sums pass a fixed family of local square tests.

Run with Python 3.9+ and its standard library. This calculation uses only the
published RSA-2048 integer. It reports finite-interval bounds, two false
positives, and the number of midpoint splits for which every cell has a
survivor. All bounds use integer or rational arithmetic.

For a candidate half-sum m put D = m*m - N. For this N, D is a square modulo
every power of 2 exactly when m is 3 or 13 modulo 16. For an odd prime r
in the study, N is a unit. There are r-1 pairs (m,y) such that y*y = D
modulo r, by writing (m-y)(m+y) = N. If D = 0 has no roots modulo r,
(r-1)/2 classes of m give a nonzero square. If D = 0 has two roots,
(r-3)/2 classes give a nonzero square. A nonzero square lifts to all
powers by Hensel's lemma.

At each of the two roots of D = 0 modulo r, the derivative 2m is a unit.
Thus each root lifts uniquely for every prescribed value of D divisible
by r modulo r**a. For each j >= 1, exactly r-1 classes modulo r**(2*j+1)
have valuation 2*j and square leading unit. They pass all powers of r.
Keeping j <= K gives a lower bound. Adding the two classes D = 0 modulo
r**(2*K+2) gives an upper bound. The latter also includes any D = 0.

Classify levels by how many odd primes divide D. For each class count, the
Chinese remainder theorem combines the individual residue progressions.
One progression modulo M contributes between L/M - 1 and L/M + 1
integers to any interval of length L. We intersect the bounds at five
truncation depths separately for each class count before summing. This
controls the ends of the two finite intervals without assuming uniformity.

Reference for square lifting: Keith Conrad, "Hensel's Lemma", Theorems
2.1 and 4.5. https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
from typing import NamedTuple


RSA_2048 = int(
    "2519590847565789349402718324004839857142928212620403202777713783604366202070"
    "7595556264018525880784406918290641249515082189298559149176184502808489120072"
    "8449926873928072877767359714183472702618963750149718246911650776133798590957"
    "0009733045974880842840179742910064245869181719511874612151517265463228221686"
    "9987549182422433637259085141865462043576798423387184774447920739934236584823"
    "8242811981638150106748104516603773060562016196762561338441436038339044149526"
    "3443219011465754445417842402092461651572335077870774981712577246796292638635"
    "6373289912154831438167899885040445364023527381951378636564391212010397122822"
    "120720357"
)


class Model(NamedTuple):
    numerators: list
    denominator: int
    progression_counts: list


def odd_primes_to(bound):
    return [r for r in range(3, bound + 1, 2)
            if all(r % a for a in range(3, isqrt(r) + 1, 2))]


def split_primes(n, primes):
    roots, no_roots = [], []
    for r in primes:
        if n % r == 0:
            raise ValueError("The local models here require primes coprime to N.")
        if pow(n, (r - 1) // 2, r) == 1:
            roots.append(r)
        else:
            no_roots.append(r)
    return roots, no_roots


def multiply_linear(coefficients, constant, linear):
    result = [0] * (len(coefficients) + 1)
    for degree, coefficient in enumerate(coefficients):
        result[degree] += constant * coefficient
        result[degree + 1] += linear * coefficient
    return result


def build_model(roots, no_roots, depth, include_tail):
    # The coefficient of z**d corresponds to exactly d primes dividing D.
    base_count = 2 * prod((r - 1) // 2 for r in no_roots)
    denominator = 16 * prod(no_roots)
    numerators = [base_count]
    counts = [base_count]
    for r in roots:
        modulus = r ** (2 * depth + 2)
        regular = (r - 3) // 2
        tail = 2 if include_tail else 0
        singular_numerator = tail + sum(
            (r - 1) * (modulus // r ** (2 * j + 1)) for j in range(1, depth + 1)
        )
        numerators = multiply_linear(numerators, regular * (modulus // r), singular_numerator)
        counts = multiply_linear(counts, regular, depth * (r - 1) + tail)
        denominator *= modulus
    return Model(numerators, denominator, counts)


def truncations(n, primes):
    if n % 32 != 5:
        raise ValueError("The two-power classes in this calculation use N = 5 mod 32.")
    roots, no_roots = split_primes(n, primes)
    return [
        (build_model(roots, no_roots, d, False), build_model(roots, no_roots, d, True))
        for d in range(5)
    ]


def count_bounds(length, models):
    size = len(models[0][0].numerators)
    lower, upper = [0] * size, [length] * size
    for inner, outer in models:
        for d in range(size):
            # Round inward only after allowance for one endpoint error per progression.
            a = (length * inner.numerators[d] + inner.denominator - 1) // inner.denominator
            b = length * outer.numerators[d] // outer.denominator
            lower[d] = max(lower[d], a - inner.progression_counts[d])
            upper[d] = min(upper[d], b + outer.progression_counts[d])
    assert all(a <= b for a, b in zip(lower, upper))
    return sum(lower), min(length, sum(upper))


def passes_odd_prime(depth_value, r):
    if depth_value == 0:
        return True
    valuation = 0
    while depth_value % r == 0:
        depth_value //= r
        valuation += 1
    return valuation % 2 == 0 and pow(depth_value, (r - 1) // 2, r) == 1


def check_by_enumeration():
    n = 23 * 67
    for lo, length, cutoff in [(0, 19_111, 5), (32_004, 400_003, 7)]:
        primes = odd_primes_to(cutoff)
        models = truncations(n, primes)
        exact = sum(m % 16 in (3, 13) and all(passes_odd_prime(m*m - n, r) for r in primes)
                    for m in range(lo, lo + length))
        lower, upper = count_bounds(length, models)
        assert lower <= exact <= upper
        print(f"Enumeration for N={n}, [{lo}, {lo + length - 1}], primes through {cutoff}"
              f"  exact {exact}, bounds [{lower}, {upper}]")
    # Independently count every coefficient of two finite upper models over
    # a full period. The exponents in each example are small enough to enumerate.
    for cutoff, depth in [(7, 0), (5, 1)]:
        primes = odd_primes_to(cutoff)
        roots, no_roots = split_primes(n, primes)
        model = build_model(roots, no_roots, depth, True)
        moduli = [r ** (2 * depth + 2) if r in roots else r for r in primes]
        squares = {m: {x*x % m for x in range(m)} for m in moduli}
        observed = [0] * len(model.numerators)
        for residue in range(model.denominator):
            value = residue * residue - n
            if residue % 16 in (3, 13) and all(value % m in squares[m] for m in moduli):
                observed[sum(value % r == 0 for r in roots)] += 1
        assert observed == model.numerators
    for modulus in (32, 64, 256, 1024):
        squares = {i*i % modulus for i in range(modulus)}
        assert all(((m*m - RSA_2048) % modulus in squares) == (m % 16 in (3, 13))
                   for m in range(modulus))
    for r in odd_primes_to(17):
        modulus = r**4
        squares = {i*i % modulus for i in range(modulus)}
        observed = sum((m*m - RSA_2048) % modulus in squares for m in range(modulus))
        has_roots = pow(RSA_2048, (r - 1) // 2, r) == 1
        expected = ((r - 3) // 2 * r**3 + (r - 1) * r + 2
                    if has_roots else (r - 1) // 2 * r**3)
        assert observed == expected
    # On small labeled products only, evaluate the actual prefix identity directly.
    checks = 0
    for p, q in combinations(odd_primes_to(31), 2):
        n = p * q
        for threshold in range(isqrt(n - 1) + 1, (n + 1) // 2 + 3):
            first = max(2, threshold - isqrt(threshold**2 - n))
            count = sum(n // d - (n - 1) // d for d in range(first, isqrt(n) + 1))
            assert count == int(p + q <= 2 * threshold)
            checks += 1
    print(f"Exact divisor-prefix identity checked at {checks:,} thresholds on small semiprimes.")


def false_witnesses(n, primes, lo, mid, hi):
    # Follow a single progression consisting entirely of regular local squares.
    residue, period = 3, 16
    for r in primes:
        local = next(x for x in range(r) if pow((x*x - n) % r, (r - 1) // 2, r) == 1)
        residue += period * (((local - residue) * pow(period, -1, r)) % r)
        period *= r
    left = mid - (mid - residue) % period
    right = left + period
    assert lo <= left <= mid < right <= hi
    assert all(m % 16 in (3, 13) and all(passes_odd_prime(m*m - n, r) for r in primes)
               for m in (left, right))
    next_prime = 709
    assert odd_primes_to(next_prime)[-2:] == [primes[-1], next_prime]
    remainders = [(m*m - n) % next_prime for m in (left, right)]
    assert all(pow(v, (next_prime - 1) // 2, next_prime) == next_prime - 1 for v in remainders)
    return left, right, remainders, period


def main():
    check_by_enumeration()
    n = RSA_2048
    assert n.bit_length() == 2048 and len(str(n)) == 617 and n % 32 == 5
    # Both factors are assumed to be 1024 bits. For the larger factor x,
    # (x + N/x)/2 increases for x >= sqrt(N).
    prime_cap = 2**1024 - 1
    lo = isqrt(n - 1) + 1
    hi = (prime_cap**2 + n) // (2 * prime_cap)
    mid = (lo + hi) // 2
    primes = odd_primes_to(701)
    models = truncations(n, primes)
    left = count_bounds(mid - lo + 1, models)
    right = count_bounds(hi - mid, models)
    share_lo = Fraction(left[0], left[0] + right[1])
    share_hi = Fraction(left[1], left[1] + right[0])
    print(f"RSA-2048 interval length  {hi - lo + 1:,}")
    for side, (lower, upper) in zip(("Left", "Right"), (left, right)):
        print(f"{side} exact integer bounds  [{lower}, {upper}]")
        print(f"{side} approximate bounds  [{Decimal(lower):.12E}, {Decimal(upper):.12E}]")
    with localcontext() as ctx:
        ctx.prec = 25
        for bound in (share_lo, share_hi):
            print(f"Left share bound (%)  {100 * Decimal(bound.numerator) / Decimal(bound.denominator)}")
    assert Fraction(49_999_996, 100_000_000) <= share_lo <= share_hi <= Fraction(50_000_004, 100_000_000)
    minus, plus, remainders, period = false_witnesses(n, primes, lo, mid, hi)
    length = hi - lo + 1
    splits = (length // period).bit_length() - 1
    assert length // (2**splits) >= period
    print(f"Left false witness   {minus}")
    print(f"Right false witness  {plus}")
    print(f"Depths modulo 709    {remainders}")
    print(f"Period length in bits  {period.bit_length()}")
    print(f"All {2**splits:,} cells after {splits} midpoint splits contain survivors.")
    # The exact prefix asks for proper divisors d <= sqrt(N) with d + N/d <= 2*mid.
    # This prints the width of that divisor interval, without enumerating it.
    first = max(2, mid - isqrt(mid*mid - n))
    print(f"Terms in the direct divisor sum at the first midpoint  {isqrt(n) - first + 1}")


if __name__ == "__main__":
    main()

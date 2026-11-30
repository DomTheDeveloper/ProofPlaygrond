"""Audit larger isolation tests on one public, factored 1,000-bit fixture."""

import argparse
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from hashlib import sha256
import json
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import secrets

from evaluator_checks import jacobi
from fixed_cutoff_reach import smaller_half_lower_bound
from prefix_rank import balanced_window
from verify_cutoff import primes_through


ARTIFACTS = Path(__file__).resolve().parents[2] / "artifacts/sawtooth-isolation-tests"
PUBLISHED_LIST = ARTIFACTS / "jacobi-1500.hex"
PANEL_SIZE = 65_536
WHEEL_CUTOFF = 251
PRIME_LIMIT = 2**19
BLOCKS = 2**1013
FIXED_DRAWS = 832
UNIVERSAL_DRAWS = 1500
# Each fixture prime is k * 2^250 + 1. The second entry is its Proth witness.
PROTH_PAIRS = (
    (1306208203802438304215161452064095639972908040122171242329539964530807732583, 5),
    (1777618805968012368029705970671357512564809083588059761657723766097405000935, 3),
)


def fixture():
    factors = []
    for k, witness in PROTH_PAIRS:
        n = (k << 250) + 1
        assert k & 1 and 0 < k < 2**250
        assert pow(witness, (n-1)//2, n) == n-1
        factors.append(n)
    q, p = factors
    n = q*p
    assert q < p <= 2*q and n.bit_length() == 1000
    return q, p, n


def wheel(primes):
    return 4 * prod(p for p in primes if 2 < p <= WHEEL_CUTOFF)


def draw_once(path, count=UNIVERSAL_DRAWS):
    """Use independent OS draws and refuse to overwrite an existing realization."""
    w = wheel(primes_through(WHEEL_CUTOFF))
    with path.open("x", encoding="ascii", newline="\n") as out:
        for _ in range(count):
            s = secrets.randbelow(w)
            while gcd(s, w) != 1:
                s = secrets.randbelow(w)
            a = w * secrets.randbits(1013) + s
            out.write(f"{a:x}\n")


def decimal_ratio(numerator, denominator):
    with localcontext() as ctx:
        ctx.prec = 12
        return str(Decimal(numerator)/Decimal(denominator))


def finite_bounds(primes):
    # Worst possible unit density for a nonsquare 0 < d < 2^997, restricted
    # to the prime divisors of d which are absent from the wheel.
    tail = []
    den = 1
    for p in primes:
        if p <= WHEEL_CUTOFF:
            continue
        if den*p >= 2**997:
            next_prime = p
            break
        tail.append(p)
        den *= p
    num = prod(p-1 for p in tail)
    rho = Fraction(num, den)
    reject = (1-Fraction(1,2**16))*rho/2
    assert reject > Fraction(4054, 10000)
    assert 8*2973**4 < 5000**4
    assert 2**624 * 2973**FIXED_DRAWS < 5000**FIXED_DRAWS
    assert 2**1125 * 2973**UNIVERSAL_DRAWS < 5000**UNIVERSAL_DRAWS
    assert len(tail) == 109 and next_prime == 971

    # For LLS Theorem 1.1 the padded conductor modulus is in [2^997,2^998).
    all_first = primes[:129]
    assert len(all_first) == 129 and prod(all_first) > 2**998
    log2lo = 2*sum(Fraction(1, (2*j+1)*3**(2*j+1)) for j in range(6))
    log2hi = log2lo + Fraction(2*9, 8*13*3**13)
    assert 997*log2lo > 690 and 998*log2hi < 692
    loglog = Fraction(131,20)
    assert sum(loglog**j/factorial(j) for j in range(14)) > 692
    prime_sqrt_bound = 692 + 2*loglog + 3 + 256*loglog**2/690
    assert prime_sqrt_bound**2 < PRIME_LIMIT
    assert len(primes)-1 == 43_389
    panel_primes = [p for p in primes if 2 < p <= 359]
    panel_period = prod(panel_primes)
    panel_mass_lower = prod((p-1)//2 for p in panel_primes)
    complete_periods = smaller_half_lower_bound(1000)//panel_period
    assert complete_periods == 4236 and complete_periods*panel_mass_lower > 56*10**125
    return dict(
        cutoff_359_period=panel_period, cutoff_359_mass_lower=panel_mass_lower,
        cutoff_359_complete_periods_per_half_lower=complete_periods,
        cutoff_359_survivors_per_half_lower=complete_periods*panel_mass_lower,
        wheel=wheel(primes), blocks=BLOCKS, max_denominator_bits=(wheel(primes)*BLOCKS-1).bit_length(),
        rough_prime_count=len(tail), last_rough_prime=tail[-1], next_rough_prime=next_prime,
        rough_product=den, rough_phi_product=num,
        rejection_lower_bound_decimal=decimal_ratio(reject.numerator, reject.denominator),
        rejection_lower_bound_rational="4054/10000", fixed_input_draws=FIXED_DRAWS,
        simultaneous_draws=UNIVERSAL_DRAWS, failure_bits=128,
        conditional_prime_cutoff=PRIME_LIMIT, conditional_odd_prime_count=len(primes)-1,
        conditional_last_prime=primes[-1], conditional_also_requires="square modulo 4",
        first_129_prime_product=prod(all_first),
        conditional_bound_squared_numerator=(prime_sqrt_bound**2).numerator,
        conditional_bound_squared_denominator=(prime_sqrt_bound**2).denominator)


def centers(first, last):
    """One midpoint from each equal-length stratum of an inclusive integer interval."""
    width = last-first+1
    assert width >= PANEL_SIZE
    return [first + (2*j+1)*width//(2*PANEL_SIZE) for j in range(PANEL_SIZE)]


def panels(low, high, u, period):
    spread = centers(low, high)
    first_index = -((u-low)//period)
    last_index = (high-u)//period
    hard = [u+j*period for j in centers(first_index, last_index)]
    assert len(set(spread+hard+[u])) == 2*PANEL_SIZE+1
    assert low <= min(hard) <= max(hard) <= high
    assert all((x-u) % period == 0 for x in hard)
    return {"stratified": spread, "old_cutoff_survivors": hard}


def false_counts(differences, moduli, passes):
    """Counts after each test that rejects at least one still-passing decoy."""
    live = differences
    history = []
    for i, m in enumerate(moduli, 1):
        after = [d for d in live if passes(d, m)]
        if len(after) < len(live):
            history.append(dict(test=i, false_remaining=len(after)))
        live = after
        if not live:
            break
    return dict(initial=len(differences), final=len(live), changes=history)


def passes_prime(d, p):
    return pow(d % p, (p-1)//2, p) != p-1


def translated_mean(n, width, primes):
    """Find the first cutoff with mean count < 1 over *all translates*."""
    modulus = mass = 1
    previous = None
    for i, p in enumerate(primes, 1):
        char = pow(n, (p-1)//2, p)
        assert char in (1, p-1)
        mass *= (p + (1 if char == 1 else -1))//2
        modulus *= p
        row = dict(cutoff=p, primes=i, mean=decimal_ratio(width*mass, modulus))
        if width*mass < modulus:
            return dict(before=previous, first_below_one=row)
        previous = row
    raise AssertionError("the supplied cutoffs never crossed mean count one")


def audit(path):
    q, p, n = fixture()
    low, high = balanced_window(n)
    u = (p+q)//2
    square = u*u-n
    assert low <= u <= high and square == ((p-q)//2)**2
    assert (high-low) < 2**496
    primes = primes_through(PRIME_LIMIT)
    bounds = finite_bounds(primes)
    odd = primes[1:]
    raw = path.read_bytes()
    tests = [int(line, 16) for line in raw.splitlines()]
    w = bounds["wheel"]
    assert len(tests) == UNIVERSAL_DRAWS and all(0 < a < w*BLOCKS and gcd(a, w) == 1 for a in tests)
    assert square % 4 in (0, 1) and all(passes_prime(square, ell) for ell in odd)
    symbols = [jacobi(square, a) for a in tests]
    assert -1 not in symbols
    def symbol_histogram(values):
        return {str(k): v for k, v in sorted(Counter(values).items())}

    results = {}
    for name, points in panels(low, high, u, w//4).items():
        differences = [x*x-n for x in points]
        assert all(0 < d < 2**997 and isqrt(d)**2 != d for d in differences)
        pc = false_counts(differences, odd, passes_prime)
        for row in pc["changes"]:
            row["prime"] = odd[row["test"]-1]
        jc = false_counts(differences, tests, lambda d, a: jacobi(d, a) != -1)
        results[name] = dict(below_mid=sum(x <= (low+high)//2 for x in points),
                             prime_tests=pc, jacobi_tests=jc)
    return dict(fixture=dict(bits=1000, q=q, p=p, n=n, half_sum=u,
                             proth_k_and_witness=PROTH_PAIRS, proth_exponent=250,
                             low=low, mid=(low+high)//2, high=high, width=high-low+1),
                bounds=bounds, jacobi_list_sha256=sha256(raw).hexdigest(),
                first_832_sha256=sha256(b"".join(raw.splitlines(keepends=True)[:FIXED_DRAWS])).hexdigest(),
                true_symbols_first_832=symbol_histogram(symbols[:FIXED_DRAWS]),
                true_symbols_all_1500=symbol_histogram(symbols),
                odd_prime_list_sha256=sha256("".join(f"{p}\n" for p in odd).encode("ascii")).hexdigest(),
                translated_mean=translated_mean(n, high-low+1, odd), panels=results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--draw-new", type=Path, help="write a fresh list and exit")
    actions.add_argument("--replay", type=Path, default=PUBLISHED_LIST, help="list to audit")
    args = parser.parse_args()
    if args.draw_new is not None:
        draw_once(args.draw_new)
    else:
        print(json.dumps(audit(args.replay), indent=2))

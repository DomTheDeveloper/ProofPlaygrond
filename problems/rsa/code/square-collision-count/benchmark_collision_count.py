"""Independent checks for ordered square collisions modulo distinct odd semiprimes.

Run beside collision_count.py in its Python environment. The evaluator receives
only the modulus and a public resource budget. Factors construct test oracles.
"""
import argparse
import json
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from math import isqrt
from pathlib import Path
from statistics import median
from time import perf_counter


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def direct_count(n):
    """Count ordered pairs by enumerating the squares of all n input residues."""
    histogram = Counter(x * x % n for x in range(n))
    return sum(size * size for size in histogram.values())


def trial_prime(n):
    """Trial primality test used only to construct the small fixtures."""
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def previous_prime(n):
    candidate = n if n % 2 else n - 1
    while not trial_prime(candidate):
        candidate -= 2
    return candidate


def proth_prime(k, exponent, witness):
    """Check a deterministic Proth primality certificate.

    For M = k*2^e+1 with odd k < 2^e, the congruence below makes the
    multiplicative order modulo each prime divisor divisible by 2^e.
    Each such prime divisor is at least 2^e+1 > sqrt(M).
    """
    check(0 < k < 1 << exponent and k % 2 == 1, "invalid Proth coefficient")
    n = (k << exponent) + 1
    check(pow(witness, (n - 1) // 2, n) == n - 1, "invalid Proth witness")
    return n


@dataclass(frozen=True)
class Fixture:
    modulus: int
    oracle: int

    @classmethod
    def from_primes(cls, p, q):
        check(p != q and p % 2 == q % 2 == 1, "expected distinct odd primes")
        return cls(p * q, (2 * p - 1) * (2 * q - 1))


def large_fixtures():
    a = 1 << 1024
    p = proth_prime(a - 21435, 1024, 3)
    q = proth_prime(a - 21481, 1024, 13)
    far_q = proth_prime(3 * (1 << 1022) - 717, 1024, 7)
    large_q = proth_prime((1 << 2046) - 649, 2048, 7)
    close = Fixture.from_primes(p, q)
    check((p + q) // 2 - (isqrt(close.modulus) + 1) == 264, "close fixture changed")
    fixtures = {
        "4096-bit small factor": Fixture.from_primes(3, large_q),
        "4096-bit close factors": close,
        "4096-bit separated factors": Fixture.from_primes(p, far_q),
    }
    for fixture in fixtures.values():
        check(fixture.modulus.bit_length() == 4096, "incorrect fixture bit length")
    return fixtures


def count_hash(value):
    size = (value.bit_length() + 7) // 8
    return sha256(value.to_bytes(size, "big")).hexdigest()


def exhaustive_check(evaluate):
    primes = [n for n in range(3, 334, 2) if trial_prime(n)]
    cases = 0
    for i, p in enumerate(primes):
        for q in primes[i + 1:]:
            n = p * q
            if n > 1000:
                break
            actual = evaluate(n)
            expected = direct_count(n)
            check(actual == expected, f"N={n}: got {actual}, expected {expected}")
            cases += 1
    return cases


def scaling_fixtures():
    for bits in (16, 24, 32, 40, 48, 56, 64):
        upper = 1 << (bits // 2)
        p = previous_prime(2 * upper // 3)
        q = previous_prime(7 * upper // 8)
        fixture = Fixture.from_primes(p, q)
        check(fixture.modulus.bit_length() == bits, "incorrect fixture bit length")
        yield fixture


def timed(evaluate, fixture, repeats=3):
    times = []
    for _ in range(repeats):
        start = perf_counter()
        count = evaluate(fixture.modulus)
        times.append(perf_counter() - start)
        check(count == fixture.oracle, "incorrect collision count")
    return median(times), count


def main():
    import platform
    from functools import partial
    from flint import __version__ as flint_version
    from collision_count import BlockBudgetExceeded, count_odd_semiprime

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-counts", type=Path, metavar="PATH",
                        help="export the full decimal N and C of the two solved 4096-bit cases")
    args = parser.parse_args()
    print(f"Python {platform.python_version()}, python-flint {flint_version}")
    print("Times are medians of three N-only calls; fixture setup is excluded.")
    block_only = partial(count_odd_semiprime, max_block_size=4096, fermat_steps=0)
    cases = exhaustive_check(block_only)
    print(f"Histogram checks: all {cases} distinct odd semiprimes through 1000 agree.")
    # These primes exceed the small-prime front end; the histogram also checks
    # the polynomial batch path independently of the CRT closed form.
    for p in (53, 59, 67, 103):
        for q in (79, 89, 131, 199):
            n = p * q
            check(block_only(n) == direct_count(n), f"block histogram mismatch: {n}")
    print("Histogram checks: 16 additional semiprimes with both factors > 47 agree.")
    print("Block path, fermat_steps=0:")
    for fixture in scaling_fixtures():
        bits = fixture.modulus.bit_length()
        block = 4096 if bits <= 48 else 1 << (bits // 4 - 1)
        evaluate = partial(count_odd_semiprime, max_block_size=block, fermat_steps=0)
        elapsed, _ = timed(evaluate, fixture)
        print(f"  {bits:2d} bits  N={fixture.modulus}  C={fixture.oracle}  "
              f"max_block_size={block}  {elapsed:.6f} s")

    fixtures = large_fixtures()
    solved = []
    for name, steps, description in (
        ("4096-bit small factor", 0, "3 times the Proth prime (2^2046 - 649) * 2^2048 + 1; witness 7."),
        ("4096-bit close factors", 265, "With A = 2^1024, the factors are (A - 21435) * A + 1 "
         "and (A - 21481) * A + 1; their Proth witnesses are 3 and 13, respectively."),
    ):
        evaluate = partial(count_odd_semiprime, max_block_size=1, fermat_steps=steps)
        elapsed, actual_count = timed(evaluate, fixtures[name])
        hashed = count_hash(actual_count)
        print(f"{name}: {elapsed:.6f} s (fermat_steps={steps}, max_block_size=1)")
        print(f"  actual C SHA-256, minimal unsigned big-endian bytes: {hashed}")
        solved.append({
            "fixture": name,
            "description": description,
            "options": {"max_block_size": 1, "fermat_steps": steps},
            "N_decimal": str(fixtures[name].modulus),
            "C_decimal": str(actual_count),
            "C_sha256": hashed,
        })

    for name, steps, block in (("4096-bit close factors", 264, 1),
                               ("4096-bit separated factors", 265, 32)):
        start = perf_counter()
        try:
            count_odd_semiprime(fixtures[name].modulus, max_block_size=block, fermat_steps=steps)
        except BlockBudgetExceeded as error:
            elapsed = perf_counter() - start
            check(error.lower_count <= fixtures[name].oracle <= error.upper_count,
                  "budget-exhaustion bounds excluded the exact count")
            width = error.upper_count - error.lower_count
            print(f"{name}: interval width has {width.bit_length()} bits, "
                  f"width/lower bound = {width/error.lower_count:.6%}")
            print(f"{name}: exhausted (fermat_steps={steps}, max_block_size={block}, "
                  f"checked_through={error.checked_through}, one call {elapsed:.6f} s)")
        else:
            raise AssertionError("expected resource-budget exhaustion")

    if args.write_counts:
        document = {
            "definition": "C is the number of ordered pairs 0 <= x,y < N with x^2 congruent to y^2 modulo N.",
            "integer_encoding": "N_decimal and C_decimal are full unsigned base-10 strings.",
            "digest_encoding": "SHA-256 of C encoded as minimal unsigned big-endian bytes.",
            "cases": solved,
        }
        args.write_counts.write_text(json.dumps(document, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()

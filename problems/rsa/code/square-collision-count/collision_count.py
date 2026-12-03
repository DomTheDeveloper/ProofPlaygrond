"""Count ordered square collisions modulo a promised product of distinct odd primes.

The input is a single integer N. Given the promise, the result is the number of
pairs 0 <= x,y < N with x*x == y*y modulo N. Uses python-flint 0.9.0.
"""

import argparse
from math import gcd, isqrt
from operator import index


class BlockBudgetExceeded(RuntimeError):
    """The allowed batches certified a prefix without encountering the smaller prime."""

    def __init__(self, max_block_size, checked_through, *, lower_count=None, upper_count=None):
        self.max_block_size = max_block_size
        self.checked_through = checked_through
        self.lower_count = lower_count
        self.upper_count = upper_count
        super().__init__(
            f"block-size limit {max_block_size} reached; "
            f"all odd candidates through {checked_through} checked"
        )


def _odd_polynomial(ring, first, stop):
    """Return the balanced product of X + 2*i + 1 for first <= i < stop."""
    if stop - first == 1:
        return ring([2 * first + 1, 1])
    middle = (first + stop) // 2
    left = _odd_polynomial(ring, first, middle)
    right = _odd_polynomial(ring, middle, stop)
    return left * right


def _batch_gcd(n, ring, done, width, side):
    """Return gcd(N, product of odd candidates at indices done+1 through done+width)."""
    blocks, tail = divmod(width, side)
    polynomial = _odd_polynomial(ring, 1, side + 1)
    points = [2 * (done + j * side) for j in range(blocks)]
    values = polynomial.multipoint_evaluate(points)
    product = 1
    for value in values:
        product = product * int(value) % n
    for i in range(done + width - tail + 1, done + width + 1):
        product = product * (2 * i + 1) % n
    return gcd(product, n)


_SMALL_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


def _count_from_divisor(n, p):
    return (2 * p - 1) * (2 * (n // p) - 1)


def count_odd_semiprime(n, *, max_block_size=4096, fermat_steps=512):
    """Return the exact collision count under the distinct-odd-semiprime promise.

    First check the odd primes through 47 and up to fermat_steps consecutive
    midpoints starting at ceil(sqrt(N)). Set fermat_steps=0 to skip midpoints.
    Batches then use side lengths 1, 2, 4, ... up to max_block_size, which is used
    once even when it is not a power of two. A side k covers at most k*k odd
    candidates. If the permitted batches run out, raise BlockBudgetExceeded.
    A larger cap allows more time and memory. The caller supplies the semiprime promise.
    """
    n = index(n)
    max_block_size = index(max_block_size)
    fermat_steps = index(fermat_steps)
    if fermat_steps < 0:
        raise ValueError("fermat_steps must be nonnegative")
    if max_block_size < 1:
        raise ValueError("max_block_size must be positive")
    if n < 15 or n % 2 == 0:
        raise ValueError("expected the product of two distinct odd primes")
    square_root = isqrt(n)
    if square_root * square_root == n:
        raise ValueError("expected the product of two distinct odd primes")

    for p in _SMALL_PRIMES:
        if n % p == 0:
            if p == n:
                raise ValueError("expected the product of two distinct odd primes")
            return _count_from_divisor(n, p)

    midpoint = square_root + 1
    difference = midpoint * midpoint - n
    for _ in range(fermat_steps):
        radius = isqrt(difference)
        if radius * radius == difference:
            p = midpoint - radius
            if p == 1:
                break
            return _count_from_divisor(n, p)
        difference += 2 * midpoint + 1
        midpoint += 1

    from flint import fmpz_mod_poly_ctx

    ring = fmpz_mod_poly_ctx(n)
    # At index i, candidate 2*i+1 is odd. Indices start at 1 (candidate 3).
    total = (square_root - 1) // 2
    done = (_SMALL_PRIMES[-1] - 1) // 2
    side_cap = 1
    while done < total:
        width = min(side_cap * side_cap, total - done)
        side = isqrt(width - 1) + 1
        divisor = _batch_gcd(n, ring, done, width, side)
        if 1 < divisor < n:
            return _count_from_divisor(n, divisor)
        if divisor == n:
            raise ValueError("batch contains both factors; semiprime promise violated")
        done += width
        if done == total:
            break
        if side_cap == max_block_size:
            checked_through = 2 * done + 1
            first_unchecked = checked_through + 2
            lower_count = max(0, 4 * n + 1 - 2 * (first_unchecked + n // first_unchecked))
            upper_count = 4 * n + 1 - 4 * (square_root + 1 + fermat_steps)
            raise BlockBudgetExceeded(
                max_block_size, checked_through, lower_count=lower_count, upper_count=upper_count
            )
        side_cap = min(2 * side_cap, max_block_size)
    raise ValueError("no divisor at or below the square root; semiprime promise violated")


def count_odd_semiprime_flint_factor(n):
    """Count using FLINT's general-purpose factorization including primality checks.

    This method attempts the full factorization. It has no factorial-block or
    midpoint search cap and can take substantial time on large inputs.
    """
    from flint import fmpz

    n = index(n)
    if n < 15 or n % 2 == 0:
        raise ValueError("expected the product of two distinct odd primes")
    factors = fmpz(n).factor()
    if len(factors) != 2:
        raise ValueError("expected the product of two distinct odd primes")
    (p, p_exponent), (q, q_exponent) = factors
    if (p_exponent != 1 or q_exponent != 1 or p == q
            or not (1 < p < n and 1 < q < n and p * q == n)
            or not (p.is_prime() and q.is_prime())):
        raise ValueError("factorization did not establish two distinct odd primes")
    return _count_from_divisor(n, int(p))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int, help="a product of two distinct odd primes")
    parser.add_argument(
        "--method", choices=("blocks", "flint-factor"), default="blocks",
        help="blocks uses bounded batches (default); flint-factor attempts full factorization",
    )
    parser.add_argument("--max-block-size", type=int, help="blocks only (default 4096)")
    parser.add_argument("--fermat-steps", type=int, help="blocks only (default 512)")
    parser.add_argument(
        "--show-interval", action="store_true",
        help="print inclusive count bounds if the block search exhausts its budget",
    )
    args = parser.parse_args()
    if args.method == "flint-factor" and (
        args.max_block_size is not None or args.fermat_steps is not None or args.show_interval
    ):
        parser.error("--max-block-size, --fermat-steps and --show-interval apply only to --method blocks")
    try:
        if args.method == "flint-factor":
            result = count_odd_semiprime_flint_factor(args.N)
        else:
            result = count_odd_semiprime(
                args.N,
                max_block_size=4096 if args.max_block_size is None else args.max_block_size,
                fermat_steps=512 if args.fermat_steps is None else args.fermat_steps,
            )
    except BlockBudgetExceeded as error:
        bounds = f"\n{error.lower_count} <= C(N) <= {error.upper_count}" if args.show_interval else ""
        parser.exit(2, f"{error}{bounds}\n")
    except ValueError as error:
        parser.exit(2, f"{error}\n")
    print(result)


if __name__ == "__main__":
    main()

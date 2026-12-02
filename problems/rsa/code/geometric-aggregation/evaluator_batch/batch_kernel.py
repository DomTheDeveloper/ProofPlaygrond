"""Exact bounded polynomial arithmetic over Z/NZ, including composite N.

Public modulus: 2 <= N <= 2**40. Public polynomial degree: <= 2048.
Coefficients ascend in degree; [] is the zero polynomial. No floating point,
field division, factoring library, third-party arithmetic backend, or cache
across calls is used.

Multiplication uses schoolbook arithmetic for <=64 coefficient pairs, a
threshold fixed before timing. Larger products use carry-safe Kronecker
packing with fixed-width little-endian byte cells. Packing/unpacking is linear
in the byte representation, rather than repeated shifts of growing integers.

Monic division uses reversed-polynomial Newton inversion with constant term
1. This is valid over composite rings; no nonunit is inverted. Product and
remainder trees support repeated evaluation points.

The semiprime_small_factor function has an explicit SEMIPRIME PROMISE:
N=p*q with primes q<=p. It returns gcd(N, floor(sqrt(N))!), equal to q under
that promise. The corresponding pointwise sum is 1+q only under that promise.
Generic factorial residues and optional general-composite gcd refinement are
separate interfaces. All input-dependent construction is inside each call.

Cost is expressed in the integer-multiplication cost M_int. Python's bigint
backend does not itself justify assuming quasi-linear multiplication; the
classical N**(1/4+o(1)) factoring bound requires an appropriate fast backend.
Real timings of this bounded Python implementation are a separate question.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from math import isqrt
from typing import Sequence

MAX_N = 1 << 40
MAX_DEGREE = 2048
SMALL_PRODUCT_PAIRS = 64


@dataclass
class OperationCounts:
    coefficient_normalizations: int = 0
    input_coefficient_bits: int = 0
    modular_reductions: int = 0
    modular_products: int = 0
    ring_additions: int = 0
    polynomial_multiplications: int = 0
    truncated_multiplications: int = 0
    schoolbook_multiplications: int = 0
    kronecker_multiplications: int = 0
    represented_coefficient_pairs: int = 0
    packed_integer_products: int = 0
    packing_bytes: int = 0
    unpacking_bytes: int = 0
    max_packed_operand_bits: int = 0
    max_convolution_length: int = 0
    inverse_calls: int = 0
    inverse_constant_shortcuts: int = 0
    newton_steps: int = 0
    monic_divisions: int = 0
    division_shortcuts: int = 0
    product_tree_builds: int = 0
    product_tree_leaves: int = 0
    product_tree_nodes: int = 0
    product_tree_levels: int = 0
    product_tree_carries: int = 0
    multipoint_calls: int = 0
    remainder_tree_nodes: int = 0
    factorial_calls: int = 0
    parameter_square_roots: int = 0
    block_coordinate_products: int = 0
    full_blocks: int = 0
    tail_terms: int = 0
    scalar_tree_builds: int = 0
    scalar_tree_nodes: int = 0
    scalar_tree_carries: int = 0
    gcd_calls: int = 0
    gcd_euclidean_steps: int = 0
    gcd_operand_bits: int = 0
    backtracking_nodes: int = 0
    backtracking_leaf_expansions: int = 0

    def to_dict(self) -> dict[str, int]:
        return asdict(self)


@dataclass(frozen=True)
class ProductTree:
    modulus: int
    points: tuple[int, ...]
    levels: tuple[tuple[tuple[int, ...], ...], ...]

    @property
    def root(self) -> tuple[int, ...]:
        return self.levels[-1][0] if self.levels else (1,)


def _check_modulus(n: int) -> None:
    if not isinstance(n, int) or isinstance(n, bool) or not 2 <= n <= MAX_N:
        raise ValueError("Require integer modulus 2 <= N <= 2^40.")


def _trim(poly: list[int]) -> list[int]:
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


class PolynomialKernel:
    """Bounded ring kernel. A supplied counter object records actual work.

    represented_coefficient_pairs is explanatory: packed multiplication
    represents those convolution pairs in one integer product; it does NOT
    execute that many scalar modular multiplications.
    """

    def __init__(self, modulus: int, stats: OperationCounts | None = None,
                 degree_cap: int = MAX_DEGREE):
        _check_modulus(modulus)
        if not isinstance(degree_cap, int) or isinstance(degree_cap, bool) or not 0 <= degree_cap <= MAX_DEGREE:
            raise ValueError("Degree cap must be an integer in [0,2048].")
        self.n = modulus
        self.stats = stats
        self.degree_cap = degree_cap

    def _residue(self, value: int) -> int:
        if not isinstance(value, int) or isinstance(value, bool):
            raise TypeError("Integer coefficients and points are required.")
        if self.stats is not None:
            self.stats.coefficient_normalizations += 1
            self.stats.input_coefficient_bits += abs(value).bit_length()
            self.stats.modular_reductions += 1
        return value % self.n

    def _poly(self, poly: Sequence[int]) -> list[int]:
        if len(poly) > self.degree_cap + 1:
            raise ValueError("Polynomial input exceeds the degree cap.")
        return _trim([self._residue(value) for value in poly])

    def _precision(self, precision: int) -> None:
        if not isinstance(precision, int) or isinstance(precision, bool) or not 0 <= precision <= self.degree_cap + 1:
            raise ValueError("Precision must lie in [0, degree_cap+1].")

    def scalar_product(self, left: int, right: int) -> int:
        """One exact ring product. Internal callers already use residues."""
        if self.stats is not None:
            self.stats.modular_products += 1
            self.stats.modular_reductions += 1
        return left * right % self.n

    def gcd_with_modulus(self, value: int) -> int:
        """Euclidean gcd, with every remainder step counted explicitly."""
        if not isinstance(value, int) or isinstance(value, bool):
            raise TypeError("Integer gcd operand required.")
        a, b = self.n, abs(value)
        if self.stats is not None:
            self.stats.gcd_calls += 1
            self.stats.gcd_operand_bits += a.bit_length() + b.bit_length()
        while b:
            a, b = b, a % b
            if self.stats is not None:
                self.stats.gcd_euclidean_steps += 1
        return a

    def _mul(self, left: Sequence[int], right: Sequence[int],
             truncate: int | None = None, force: str | None = None) -> list[int]:
        stats = self.stats
        if stats is not None:
            stats.polynomial_multiplications += 1
            stats.truncated_multiplications += truncate is not None
        if truncate is not None:
            self._precision(truncate)
            if truncate == 0:
                return []
            left, right = left[:truncate], right[:truncate]
        if not left or not right:
            return []
        full_length = len(left) + len(right) - 1
        out_length = full_length if truncate is None else min(full_length, truncate)
        if out_length > self.degree_cap + 1:
            raise ValueError("Polynomial output exceeds the degree cap; use truncation.")
        if stats is not None:
            stats.max_convolution_length = max(stats.max_convolution_length, full_length)
        if force == "schoolbook" or (force is None and len(left) * len(right) <= SMALL_PRODUCT_PAIRS):
            result = [0] * out_length
            pairs = 0
            for i, x in enumerate(left):
                stop = min(len(right), out_length - i)
                if stop <= 0:
                    break
                pairs += stop
                for j in range(stop):
                    result[i + j] = (result[i + j] + x * right[j]) % self.n
            if stats is not None:
                stats.schoolbook_multiplications += 1
                stats.represented_coefficient_pairs += pairs
                stats.modular_products += pairs
                stats.ring_additions += pairs
                stats.modular_reductions += pairs
            return _trim(result)
        # Every unreduced coefficient is <= min(lengths)*(N-1)^2.
        bound = min(len(left), len(right)) * (self.n - 1) ** 2
        cell_bytes = max(1, (bound.bit_length() + 7) // 8)
        left_bytes = b"".join(x.to_bytes(cell_bytes, "little") for x in left)
        right_bytes = b"".join(x.to_bytes(cell_bytes, "little") for x in right)
        packed_left = int.from_bytes(left_bytes, "little")
        packed_right = int.from_bytes(right_bytes, "little")
        packed_result = packed_left * packed_right
        raw = packed_result.to_bytes(full_length * cell_bytes, "little")
        result = [
            int.from_bytes(raw[i * cell_bytes:(i + 1) * cell_bytes], "little") % self.n
            for i in range(out_length)
        ]
        if stats is not None:
            stats.kronecker_multiplications += 1
            stats.packed_integer_products += 1
            stats.represented_coefficient_pairs += len(left) * len(right)
            stats.packing_bytes += len(left_bytes) + len(right_bytes)
            stats.unpacking_bytes += len(raw)
            stats.modular_reductions += out_length
            stats.max_packed_operand_bits = max(
                stats.max_packed_operand_bits, packed_left.bit_length(), packed_right.bit_length()
            )
        return _trim(result)

    def multiply(self, left: Sequence[int], right: Sequence[int],
                 truncate: int | None = None) -> list[int]:
        return self._mul(self._poly(left), self._poly(right), truncate)

    def multiply_kronecker(self, left: Sequence[int], right: Sequence[int],
                           truncate: int | None = None) -> list[int]:
        return self._mul(self._poly(left), self._poly(right), truncate, "kronecker")

    def multiply_schoolbook(self, left: Sequence[int], right: Sequence[int],
                            truncate: int | None = None) -> list[int]:
        return self._mul(self._poly(left), self._poly(right), truncate, "schoolbook")

    def _inverse(self, poly: Sequence[int], precision: int) -> list[int]:
        self._precision(precision)
        stats = self.stats
        if stats is not None:
            stats.inverse_calls += 1
        if precision == 0:
            return []
        if not poly or poly[0] != 1:
            raise ValueError("Newton series inversion requires constant term exactly 1 modulo N.")
        if len(poly) == 1:
            if stats is not None:
                stats.inverse_constant_shortcuts += 1
            return [1]
        inverse, known = [1], 1
        while known < precision:
            width = min(2 * known, precision)
            product = self._mul(poly[:width], inverse, width)
            correction = [
                ((2 if i == 0 else 0) - coefficient) % self.n
                for i, coefficient in enumerate(product)
            ]
            if stats is not None:
                stats.newton_steps += 1
                stats.ring_additions += len(product)
                stats.modular_reductions += len(product)
            inverse = self._mul(inverse, _trim(correction), width)
            known = width
        return inverse

    def inverse_series(self, poly: Sequence[int], precision: int) -> list[int]:
        return self._inverse(self._poly(poly), precision)

    def _divmod(self, dividend: Sequence[int],
                divisor: Sequence[int]) -> tuple[list[int], list[int]]:
        stats = self.stats
        if stats is not None:
            stats.monic_divisions += 1
        if not divisor:
            raise ZeroDivisionError("Zero polynomial divisor.")
        if divisor[-1] != 1:
            raise ValueError("Polynomial division requires a monic divisor.")
        if len(dividend) < len(divisor):
            if stats is not None:
                stats.division_shortcuts += 1
            return [], list(dividend)
        if len(divisor) == 1:
            if stats is not None:
                stats.division_shortcuts += 1
            return list(dividend), []
        precision = len(dividend) - len(divisor) + 1
        reversed_dividend = list(reversed(dividend))[:precision]
        reversed_divisor = list(reversed(divisor))
        inverse = self._inverse(reversed_divisor, precision)
        reversed_quotient = self._mul(reversed_dividend, inverse, precision)
        # Padding is essential: missing high reversed coefficients become
        # low zero coefficients of the unreversed quotient.
        reversed_quotient += [0] * (precision - len(reversed_quotient))
        quotient = _trim(list(reversed(reversed_quotient)))
        remainder_length = len(divisor) - 1
        low_product = self._mul(quotient, divisor, remainder_length)
        remainder = [
            ((dividend[i] if i < len(dividend) else 0)
             - (low_product[i] if i < len(low_product) else 0)) % self.n
            for i in range(remainder_length)
        ]
        if stats is not None:
            stats.ring_additions += remainder_length
            stats.modular_reductions += remainder_length
        return quotient, _trim(remainder)

    def monic_divmod(self, dividend: Sequence[int],
                     divisor: Sequence[int]) -> tuple[list[int], list[int]]:
        return self._divmod(self._poly(dividend), self._poly(divisor))

    def monic_remainder(self, dividend: Sequence[int],
                         divisor: Sequence[int]) -> list[int]:
        return self.monic_divmod(dividend, divisor)[1]

    def product_tree(self, points: Sequence[int]) -> ProductTree:
        """Build all monic factors X-point and their complete product tree."""
        if len(points) > self.degree_cap:
            raise ValueError("Point count exceeds the polynomial degree cap.")
        normalized = tuple(self._residue(point) for point in points)
        stats = self.stats
        if stats is not None:
            stats.product_tree_builds += 1
            stats.product_tree_leaves += len(points)
        if not points:
            return ProductTree(self.n, normalized, ())
        leaves = tuple(((-point) % self.n, 1) for point in normalized)
        if stats is not None:
            stats.ring_additions += len(points)
            stats.modular_reductions += len(points)
        levels = [leaves]
        level = leaves
        while len(level) > 1:
            following = []
            for i in range(0, len(level), 2):
                if i + 1 == len(level):
                    following.append(level[i])
                    if stats is not None:
                        stats.product_tree_carries += 1
                else:
                    following.append(tuple(self._mul(level[i], level[i + 1])))
            level = tuple(following)
            levels.append(level)
        if stats is not None:
            stats.product_tree_nodes += sum(map(len, levels))
            stats.product_tree_levels += len(levels)
        return ProductTree(self.n, normalized, tuple(levels))

    def _evaluate_tree(self, poly: Sequence[int], tree: ProductTree) -> list[int]:
        if tree.modulus != self.n:
            raise ValueError("The product tree belongs to a different modulus.")
        if len(tree.points) > self.degree_cap:
            raise ValueError("The product tree exceeds this kernel's degree cap.")
        stats = self.stats
        if stats is not None:
            stats.multipoint_calls += 1
        if not tree.points:
            return []
        remainders = [self._divmod(poly, tree.root)[1]]
        if stats is not None:
            stats.remainder_tree_nodes += 1
        for level in reversed(tree.levels[:-1]):
            remainders = [
                self._divmod(remainders[i // 2], divisor)[1]
                for i, divisor in enumerate(level)
            ]
            if stats is not None:
                stats.remainder_tree_nodes += len(level)
        if any(len(remainder) > 1 for remainder in remainders):
            raise ArithmeticError("A linear-leaf remainder is not constant.")
        return [remainder[0] if remainder else 0 for remainder in remainders]

    def evaluate_tree(self, poly: Sequence[int], tree: ProductTree) -> list[int]:
        """Use an explicitly supplied tree; its prior construction is separate."""
        return self._evaluate_tree(self._poly(poly), tree)

    def multipoint(self, poly: Sequence[int], points: Sequence[int]) -> list[int]:
        """Build the evaluation product tree inside this call."""
        normalized = self._poly(poly)
        tree = self.product_tree(points)
        return self._evaluate_tree(normalized, tree)

    def scalar_product_tree(self, values: Sequence[int]) -> tuple[tuple[int, ...], ...]:
        """Exact product tree of residues, used only by optional gcd refinement."""
        if len(values) > self.degree_cap:
            raise ValueError("Scalar-tree leaf count exceeds the cap.")
        leaves = tuple(self._residue(value) for value in values)
        if self.stats is not None:
            self.stats.scalar_tree_builds += 1
        if not leaves:
            return ()
        levels = [leaves]
        current = leaves
        while len(current) > 1:
            following = []
            for i in range(0, len(current), 2):
                if i + 1 == len(current):
                    following.append(current[i])
                    if self.stats is not None:
                        self.stats.scalar_tree_carries += 1
                else:
                    following.append(self.scalar_product(current[i], current[i + 1]))
            current = tuple(following)
            levels.append(current)
        if self.stats is not None:
            self.stats.scalar_tree_nodes += sum(map(len, levels))
        return tuple(levels)


def _check_block_arguments(kernel: PolynomialKernel, block_size: int, count: int) -> None:
    for name, value in (("block size", block_size), ("block count", count)):
        if not isinstance(value, int) or isinstance(value, bool) or not 0 <= value <= kernel.degree_cap:
            raise ValueError(f"{name} must lie in [0, degree_cap].")


def _block_products(kernel: PolynomialKernel, block_size: int, count: int) -> list[int]:
    _check_block_arguments(kernel, block_size, count)
    # Both input-dependent trees are built within this call.
    factor_tree = kernel.product_tree([-j for j in range(1, block_size + 1)])
    points = [index * block_size for index in range(count)]
    evaluation_tree = kernel.product_tree(points)
    if kernel.stats is not None:
        kernel.stats.full_blocks += count
        kernel.stats.block_coordinate_products += count
    return kernel._evaluate_tree(factor_tree.root, evaluation_tree)


def consecutive_block_products(n: int, block_size: int, count: int | None = None,
                               *, stats: OperationCounts | None = None) -> list[int]:
    """Return products of k*B+1,...,(k+1)*B modulo N for k=0,...,count-1.

    The default count is B. Empty blocks have product 1. This generic ring
    operation does not apply the semiprime pointwise identity.
    """
    kernel = PolynomialKernel(n, stats)
    if count is None:
        count = block_size
    return _block_products(kernel, block_size, count)


def _factorial_parameters(n: int, m: int | None,
                         stats: OperationCounts | None = None) -> tuple[int, int, int, int]:
    maximum = isqrt(n)
    if stats is not None:
        stats.parameter_square_roots += 1
    if m is None:
        m = maximum
    if not isinstance(m, int) or isinstance(m, bool) or not 0 <= m <= maximum:
        raise ValueError("Factorial limit must lie in [0, floor(sqrt(N))].")
    if m == 0:
        return 0, 0, 0, 0
    block_size = isqrt(m)
    if stats is not None:
        stats.parameter_square_roots += 1
    block_size += block_size * block_size < m
    count, tail = divmod(m, block_size)
    return m, block_size, count, tail


def _factorial_parts(kernel: PolynomialKernel, m: int | None) -> tuple[int, int, int, list[int]]:
    m, block_size, count, tail = _factorial_parameters(kernel.n, m, kernel.stats)
    if kernel.stats is not None:
        kernel.stats.factorial_calls += 1
    if m == 0:
        return 0, 0, 1, []
    values = _block_products(kernel, block_size, count)
    tail_start = count * block_size + 1
    if m - tail_start + 1 != tail:
        raise ArithmeticError("Factorial block partition is inconsistent.")
    return m, block_size, tail_start, values


def _factorial_residue(kernel: PolynomialKernel, m: int | None) -> int:
    m, _, tail_start, values = _factorial_parts(kernel, m)
    value = 1
    for block_value in values:
        value = kernel.scalar_product(value, block_value)
    for integer in range(tail_start, m + 1):
        value = kernel.scalar_product(value, kernel._residue(integer))
        if kernel.stats is not None:
            kernel.stats.tail_terms += 1
    return value


def factorial_mod_batched(n: int, m: int | None = None,
                          *, stats: OperationCounts | None = None) -> int:
    """Exact m! modulo N for every admitted modulus; default m=floor(sqrt(N)).

    All polynomial construction, point construction, tree construction,
    modular multiplication and the partial final block occur within this call.
    """
    return _factorial_residue(PolynomialKernel(n, stats), m)


def factorial_gcd(n: int, m: int | None = None,
                  *, stats: OperationCounts | None = None) -> int:
    """Exact gcd(N,m!) on arbitrary admitted N; no assertion that this is prime."""
    kernel = PolynomialKernel(n, stats)
    residue = _factorial_residue(kernel, m)
    return kernel.gcd_with_modulus(residue)


def semiprime_small_factor(n: int, *, stats: OperationCounts | None = None) -> int:
    """PROMISE: N=p*q with primes q<=p. Return q using N alone.

    The promise is not verified by this function. All setup is performed in
    the call. The underlying gcd is meaningful on general N, but does not
    generally equal a prime factor there.
    """
    return factorial_gcd(n, stats=stats)


def semiprime_pointwise(n: int, *, stats: OperationCounts | None = None) -> int:
    """PROMISE: N=p*q with primes q<=p. Return G_isqrt(N)(N)=1+q.

    This identity is not asserted for arbitrary composites or for primes.
    """
    return 1 + semiprime_small_factor(n, stats=stats)


def _walk_gcd_tree(
    kernel: PolynomialKernel,
    levels: tuple[tuple[int, ...], ...],
    leaf_refiner=None,
) -> int | None:
    if not levels:
        kernel.gcd_with_modulus(1)
        return None

    def visit(level: int, index: int) -> int | None:
        if kernel.stats is not None:
            kernel.stats.backtracking_nodes += 1
        divisor = kernel.gcd_with_modulus(levels[level][index])
        if 1 < divisor < kernel.n:
            return divisor
        if divisor == 1:
            return None
        if level == 0:
            return leaf_refiner(index) if leaf_refiner is not None else None
        children = levels[level - 1]
        for child in (2 * index, 2 * index + 1):
            if child < len(children):
                found = visit(level - 1, child)
                if found is not None:
                    return found
        return None

    return visit(len(levels) - 1, 0)


def recover_factor(n: int, m: int | None = None,
                   *, stats: OperationCounts | None = None) -> int | None:
    """Bounded optional general-composite recovery, separate from promised G.

    Build the complete batched factorial data and a scalar product tree.
    A gcd=N node is split using its children. If an entire polynomial block
    still has gcd=N, build a scalar tree for that block's individual integers
    and descend it. Every construction, modular product and gcd is counted.
    Return a proper divisor when found, otherwise None; no primality claim.
    """
    kernel = PolynomialKernel(n, stats)
    m, block_size, tail_start, values = _factorial_parts(kernel, m)
    ranges = [(index * block_size + 1, (index + 1) * block_size)
              for index in range(len(values))]
    if tail_start <= m:
        tail_product = 1
        for integer in range(tail_start, m + 1):
            tail_product = kernel.scalar_product(tail_product, kernel._residue(integer))
            if stats is not None:
                stats.tail_terms += 1
        values.append(tail_product)
        ranges.append((tail_start, m))
    tree = kernel.scalar_product_tree(values)

    def refine(index: int) -> int | None:
        if stats is not None:
            stats.backtracking_leaf_expansions += 1
        first, last = ranges[index]
        individual_tree = kernel.scalar_product_tree(range(first, last + 1))
        return _walk_gcd_tree(kernel, individual_tree)

    return _walk_gcd_tree(kernel, tree, refine)


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--eval", type=int, default=143)
    parser.add_argument("--recover", action="store_true",
                        help="Use the separate general-composite gcd refinement.")
    args = parser.parse_args()
    counts = OperationCounts()
    if args.recover:
        value = recover_factor(args.eval, stats=counts)
        report = {"N": args.eval, "proper_divisor": value, "counts": counts.to_dict()}
    else:
        value = factorial_gcd(args.eval, stats=counts)
        report = {"N": args.eval, "gcd_with_factorial": value,
                  "semiprime_interpretation": "Equals q only under N=p*q with primes q<=p.",
                  "counts": counts.to_dict()}
    print(json.dumps(report, indent=2))

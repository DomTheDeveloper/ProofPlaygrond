"""A bounded, exact implicit geometric product over composite modular rings.

Q_K(A,q) = product(1 - A*q**k, k=0,...,K-1) mod N.
Require 2 <= N <= 2**40, 0 <= K <= 2**20, and gcd(q,N)=1.
This is an algebra primitive; it contains no factor search or gcd recovery.

Each call constructs its own block polynomial.  If s=ceil(sqrt(K)),
t=K//s, and r=K-s*t, construct P_s(X)=product(1-q**i*X,i<s),
evaluate P_s(A*(q**s)**j) for j<t, multiply the values and the r tail
factors.  Polynomial construction uses doubling and coefficient scaling;
geometric evaluation uses the frozen, single-convolution kernel.  No inverse
of A or of a difference of points is used.  Repeated points and q=1 work.

The source kernels in ../evaluator_batch are imported unchanged.  Their
degree cap is 2048; here s+t <= 2048.  Setup, input validation, coefficient
construction, evaluation, and the tail all occur inside the public call.
Counters in the three supplied count objects are complementary, not additive:
the local product categories below and GeometricCounts partition some of the
scalar products already included in OperationCounts.modular_products.

Public research byline: Dom the Developer.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from math import isqrt
from pathlib import Path
import sys

_KERNEL_DIRECTORY = Path(__file__).resolve().parent.parent / "evaluator_batch"
if str(_KERNEL_DIRECTORY) not in sys.path:
    sys.path.insert(0, str(_KERNEL_DIRECTORY))

from batch_kernel import OperationCounts, PolynomialKernel
from geometric_batch import GeometricCounts, geometric_evaluate

__author__ = "Dom the Developer"
MAX_IMPLICIT_LENGTH = 1 << 20


@dataclass
class PochhammerCounts:
    calls: int = 0
    input_modular_reductions: int = 0
    input_integer_bits: int = 0
    parameter_square_roots: int = 0
    zero_length_calls: int = 0
    construction_nodes: int = 0
    construction_doublings: int = 0
    construction_odd_extensions: int = 0
    construction_coefficient_products: int = 0
    construction_power_products: int = 0
    construction_modular_negations: int = 0
    argument_coefficient_products: int = 0
    argument_power_products: int = 0
    evaluated_full_blocks: int = 0
    full_block_output_products: int = 0
    tail_setup_power_calls: int = 0
    tail_setup_power_products: int = 0
    tail_initial_argument_products: int = 0
    tail_argument_products: int = 0
    tail_factor_subtractions: int = 0
    tail_modular_reductions: int = 0
    tail_output_products: int = 0
    max_implicit_length: int = 0
    max_block_degree: int = 0
    max_full_blocks: int = 0
    tail_terms: int = 0

    def to_dict(self) -> dict[str, int]:
        return asdict(self)


def _integer(value: int, label: str) -> None:
    if not isinstance(value, int) or isinstance(value, bool):
        raise TypeError(f"{label} must be an integer.")


def _validate(kernel: PolynomialKernel, A: int, q: int, length: int,
              stats: PochhammerCounts | None) -> tuple[int, int]:
    if not isinstance(kernel, PolynomialKernel):
        raise TypeError("A PolynomialKernel instance is required.")
    for value, label in ((A, "A"), (q, "q"), (length, "length")):
        _integer(value, label)
    if not 0 <= length <= MAX_IMPLICIT_LENGTH:
        raise ValueError("Require 0 <= length <= 2**20.")
    if stats is not None:
        stats.calls += 1
        stats.input_modular_reductions += 2
        stats.input_integer_bits += abs(A).bit_length() + abs(q).bit_length()
        stats.max_implicit_length = max(stats.max_implicit_length, length)
    A, q = A % kernel.n, q % kernel.n
    if kernel.gcd_with_modulus(q) != 1:
        raise ValueError("q must be a unit modulo the modulus.")
    return A, q


def _build_block(kernel: PolynomialKernel, q: int, degree: int,
                 stats: PochhammerCounts | None) -> tuple[list[int], int]:
    """Return P_degree(X), q**degree; use no field divisions."""
    if stats is not None:
        stats.construction_nodes += 1
    if degree == 0:
        return [1], 1
    if degree == 1:
        return [1, kernel.n - 1], q
    half = degree // 2
    previous, q_half = _build_block(kernel, q, half, stats)

    # P_(2h)(X)=P_h(X)*P_h(q**h X).
    shifted = []
    power = 1
    for i, coefficient in enumerate(previous):
        shifted.append(kernel.scalar_product(coefficient, power))
        if stats is not None:
            stats.construction_coefficient_products += 1
        if i + 1 < len(previous):
            power = kernel.scalar_product(power, q_half)
            if stats is not None:
                stats.construction_power_products += 1
    result = kernel.multiply(previous, shifted)
    q_even = kernel.scalar_product(q_half, q_half)
    if stats is not None:
        stats.construction_doublings += 1
        stats.construction_power_products += 1
    if degree % 2:
        result = kernel.multiply(result, [1, (-q_even) % kernel.n])
        q_even = kernel.scalar_product(q_even, q)
        if stats is not None:
            stats.construction_odd_extensions += 1
            stats.construction_modular_negations += 1
            stats.construction_power_products += 1
    return result, q_even


def _power(kernel: PolynomialKernel, base: int, exponent: int,
           stats: PochhammerCounts | None) -> int:
    if stats is not None:
        stats.tail_setup_power_calls += 1
    result = 1
    while exponent:
        if exponent & 1:
            result = kernel.scalar_product(result, base)
            if stats is not None:
                stats.tail_setup_power_products += 1
        exponent >>= 1
        if exponent:
            base = kernel.scalar_product(base, base)
            if stats is not None:
                stats.tail_setup_power_products += 1
    return result


def q_pochhammer(kernel: PolynomialKernel, A: int, q: int, length: int, *,
                 stats: PochhammerCounts | None = None,
                 geometric_stats: GeometricCounts | None = None) -> int:
    """Return Q_length(A,q) modulo kernel.n, with all setup inside the call."""
    A, q = _validate(kernel, A, q, length, stats)
    if length == 0:
        if stats is not None:
            stats.zero_length_calls += 1
        return 1
    block = isqrt(length)
    block += block * block < length
    full, tail = divmod(length, block)
    if block + full > 2048:
        raise ValueError("Require block degree + evaluation count <= 2048.")
    if stats is not None:
        stats.parameter_square_roots += 1
        stats.max_block_degree = max(stats.max_block_degree, block)
        stats.max_full_blocks = max(stats.max_full_blocks, full)
        stats.evaluated_full_blocks += full
        stats.tail_terms += tail

    poly, gamma = _build_block(kernel, q, block, stats)
    # Absorb A into coefficients instead of inverting A.
    scaled = []
    power = 1
    for i, coefficient in enumerate(poly):
        scaled.append(kernel.scalar_product(coefficient, power))
        if stats is not None:
            stats.argument_coefficient_products += 1
        if i + 1 < len(poly):
            power = kernel.scalar_product(power, A)
            if stats is not None:
                stats.argument_power_products += 1
    values = geometric_evaluate(
        kernel, scaled, gamma, full, stats=geometric_stats
    )
    result = 1
    for value in values:
        result = kernel.scalar_product(result, value)
        if stats is not None:
            stats.full_block_output_products += 1

    if tail:
        current = kernel.scalar_product(A, _power(kernel, gamma, full, stats))
        if stats is not None:
            stats.tail_initial_argument_products += 1
        for index in range(tail):
            factor = (1 - current) % kernel.n
            result = kernel.scalar_product(result, factor)
            if stats is not None:
                stats.tail_factor_subtractions += 1
                stats.tail_modular_reductions += 1
                stats.tail_output_products += 1
            if index + 1 < tail:
                current = kernel.scalar_product(current, q)
                if stats is not None:
                    stats.tail_argument_products += 1
    return result


def q_pochhammer_value(modulus: int, A: int, q: int, length: int, *,
                       stats: PochhammerCounts | None = None,
                       kernel_stats: OperationCounts | None = None,
                       geometric_stats: GeometricCounts | None = None) -> int:
    """Construct a fresh kernel and compute the bounded implicit product."""
    return q_pochhammer(
        PolynomialKernel(modulus, kernel_stats), A, q, length,
        stats=stats, geometric_stats=geometric_stats,
    )


def streamed_pochhammer_value(modulus: int, A: int, q: int, length: int) -> int:
    """Matched direct recurrence, with identical public bounds and validation.

    It uses inlined arithmetic, does not construct a list, and does not stop
    early on a zero product.  The frozen benchmark contains only unit factors,
    so a zero-product shortcut cannot change that comparison.
    """
    kernel = PolynomialKernel(modulus)
    A, q = _validate(kernel, A, q, length, None)
    result, current = 1, A
    for index in range(length):
        result = result * (1 - current) % modulus
        if index + 1 < length:
            current = current * q % modulus
    return result

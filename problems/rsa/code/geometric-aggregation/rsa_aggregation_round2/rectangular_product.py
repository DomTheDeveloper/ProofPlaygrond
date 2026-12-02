"""Bounded rectangular algebra, by Dom the Developer.

R(c,u,v;A,B)=product(1-c*u**i*v**j,i<A,j<B) modulo N.
Require 2<=N<=2**40, 0<=A,B<=2**20, A*B<=2**20, unit u,v;
c need not be a unit. No factor search or access to generated factor data.

Swap axes to A<=B, set s=floor(sqrt(B/A)), t=B//s, r=B%s. Build
P(X)=product(1-u**i*v**j*X,i<A,j<s) by recursive geometric scaling.
Evaluate P(c*(v**s)**k), k<t, and stream the A*r tail factors.
Degree d=A*s<=sqrt(AB)<=1024 and t<=2sqrt(AB)<=2048, so at most
two unchanged geometric-evaluator calls suffice. Never invert c or point
differences; never list AB factors. All construction is inside each call.

RectangleCounts and GeometricCounts partition scalar products already in
OperationCounts.modular_products; do not add these category totals again.
The unchanged polynomial kernel counts actual packed convolution work.
Python timings do not establish a quasi-linear multiplication backend.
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
_PREVIOUS_DIRECTORY = Path(__file__).resolve().parent.parent / "rsa_1024_validation"
if str(_PREVIOUS_DIRECTORY) not in sys.path:
    sys.path.insert(0,str(_PREVIOUS_DIRECTORY))
from q_pochhammer import PochhammerCounts, q_pochhammer_value

__author__ = "Dom the Developer"
MAX_FACTORS = 1 << 20
MAX_GEOMETRIC_SIZE = 2048


@dataclass
class RectangleCounts:
    calls: int = 0
    normalized_arguments: int = 0
    input_integer_bits: int = 0
    input_modular_reductions: int = 0
    dimension_products: int = 0
    dimension_swaps: int = 0
    empty_rectangles: int = 0
    parameter_square_roots: int = 0
    parameter_divisions: int = 0
    parameter_products: int = 0
    construction_nodes: int = 0
    construction_doublings: int = 0
    construction_odd_extensions: int = 0
    construction_poly_multiplications: int = 0
    construction_scalings: int = 0
    construction_coefficient_products: int = 0
    construction_power_products: int = 0
    argument_scalings: int = 0
    argument_coefficient_products: int = 0
    argument_power_products: int = 0
    setup_power_calls: int = 0
    setup_power_exponent_bits: int = 0
    setup_power_products: int = 0
    geometric_chunks: int = 0
    evaluated_full_blocks: int = 0
    full_block_output_products: int = 0
    tail_initial_argument_products: int = 0
    tail_argument_products: int = 0
    tail_factor_subtractions: int = 0
    tail_modular_reductions: int = 0
    tail_output_products: int = 0
    max_implicit_factors: int = 0
    max_block_length: int = 0
    max_block_degree: int = 0
    max_full_blocks: int = 0
    max_chunk_points: int = 0
    tail_terms: int = 0
    independent_row_calls: int = 0
    independent_row_output_products: int = 0
    independent_row_argument_products: int = 0

    def to_dict(self) -> dict[str, int]:
        return asdict(self)


def _integer(value: int, label: str) -> None:
    if not isinstance(value, int) or isinstance(value, bool):
        raise TypeError(f"{label} must be an integer.")


def _validate(kernel: PolynomialKernel, c: int, u: int, v: int,
              A: int, B: int, stats: RectangleCounts | None
              ) -> tuple[int, int, int]:
    if not isinstance(kernel, PolynomialKernel):
        raise TypeError("A PolynomialKernel instance is required.")
    if kernel.degree_cap != MAX_GEOMETRIC_SIZE:
        raise ValueError("This interface requires degree_cap=2048.")
    for value, label in ((c,"c"),(u,"u"),(v,"v"),(A,"A"),(B,"B")):
        _integer(value, label)
    if not 0 <= A <= MAX_FACTORS or not 0 <= B <= MAX_FACTORS:
        raise ValueError("Require each dimension in [0,2**20].")
    total = A * B
    if total > MAX_FACTORS:
        raise ValueError("Require A*B<=2**20.")
    if stats is not None:
        stats.calls += 1
        stats.normalized_arguments += 3
        stats.input_integer_bits += sum(abs(x).bit_length() for x in (c,u,v))
        stats.input_modular_reductions += 3
        stats.dimension_products += 1
        stats.max_implicit_factors = max(stats.max_implicit_factors, total)
    c, u, v = c % kernel.n, u % kernel.n, v % kernel.n
    # Both units are validated even for empty products and c=0.
    if kernel.gcd_with_modulus(u) != 1:
        raise ValueError("u must be a unit modulo N.")
    if kernel.gcd_with_modulus(v) != 1:
        raise ValueError("v must be a unit modulo N.")
    return c, u, v


def _scale(kernel: PolynomialKernel, poly: list[int], argument: int,
           stats: RectangleCounts | None, *, construction: bool) -> list[int]:
    """Return poly(argument*X), without dividing by the argument."""
    result, power = [], 1
    for i, coefficient in enumerate(poly):
        result.append(kernel.scalar_product(coefficient, power))
        if i + 1 < len(poly):
            power = kernel.scalar_product(power, argument)
    if stats is not None:
        if construction:
            stats.construction_scalings += 1
            stats.construction_coefficient_products += len(poly)
            stats.construction_power_products += max(0,len(poly)-1)
        else:
            stats.argument_scalings += 1
            stats.argument_coefficient_products += len(poly)
            stats.argument_power_products += max(0,len(poly)-1)
    return result


def _geometric_copies(kernel: PolynomialKernel, seed: list[int], ratio: int,
                      count: int, stats: RectangleCounts | None
                      ) -> tuple[list[int], int]:
    """Return product(seed(ratio**i*X),i<count), ratio**count."""
    if stats is not None:
        stats.construction_nodes += 1
    if count == 0:
        return [1], 1
    if count == 1:
        return list(seed), ratio
    half = count // 2
    previous, ratio_half = _geometric_copies(kernel,seed,ratio,half,stats)
    shifted = _scale(kernel,previous,ratio_half,stats,construction=True)
    result = kernel.multiply(previous,shifted)
    ratio_even = kernel.scalar_product(ratio_half,ratio_half)
    if stats is not None:
        stats.construction_doublings += 1
        stats.construction_poly_multiplications += 1
        stats.construction_power_products += 1
    if count % 2:
        last = _scale(kernel,seed,ratio_even,stats,construction=True)
        result = kernel.multiply(result,last)
        ratio_even = kernel.scalar_product(ratio_even,ratio)
        if stats is not None:
            stats.construction_odd_extensions += 1
            stats.construction_poly_multiplications += 1
            stats.construction_power_products += 1
    return result, ratio_even


def _power(kernel: PolynomialKernel, base: int, exponent: int,
           stats: RectangleCounts | None) -> int:
    if stats is not None:
        stats.setup_power_calls += 1
        stats.setup_power_exponent_bits += exponent.bit_length()
    result = 1
    while exponent:
        if exponent & 1:
            result = kernel.scalar_product(result,base)
            if stats is not None:
                stats.setup_power_products += 1
        exponent >>= 1
        if exponent:
            base = kernel.scalar_product(base,base)
            if stats is not None:
                stats.setup_power_products += 1
    return result


def rectangular_product(kernel: PolynomialKernel, c: int, u: int, v: int,
                        A: int, B: int, *,
                        stats: RectangleCounts | None = None,
                        geometric_stats: GeometricCounts | None = None) -> int:
    """Evaluate the rectangle with fresh construction inside this call."""
    c, u, v = _validate(kernel,c,u,v,A,B,stats)
    if A == 0 or B == 0:
        if stats is not None:
            stats.empty_rectangles += 1
        return 1
    if A > B:
        A, B, u, v = B, A, v, u
        if stats is not None:
            stats.dimension_swaps += 1
    block = isqrt(B // A)
    full, tail = divmod(B,block)
    degree = A * block
    chunk_capacity = MAX_GEOMETRIC_SIZE - degree
    assert 1 <= degree <= 1024 and full <= 2048 and chunk_capacity >= 1024
    if stats is not None:
        stats.parameter_square_roots += 1
        stats.parameter_divisions += 2
        stats.parameter_products += 2
        stats.max_block_length = max(stats.max_block_length,block)
        stats.max_block_degree = max(stats.max_block_degree,degree)
        stats.max_full_blocks = max(stats.max_full_blocks,full)
        stats.tail_terms += A * tail
    seed, gamma = _geometric_copies(kernel,[1,kernel.n-1],v,block,stats)
    poly, _ = _geometric_copies(kernel,seed,u,A,stats)
    assert len(poly) == degree + 1
    scaled = _scale(kernel,poly,c,stats,construction=False)

    result, offset = 1, 0
    while offset < full:
        count = min(full-offset,chunk_capacity)
        values = geometric_evaluate(kernel,scaled,gamma,count,stats=geometric_stats)
        if stats is not None:
            stats.geometric_chunks += 1
            stats.evaluated_full_blocks += count
            stats.max_chunk_points = max(stats.max_chunk_points,count)
        for value in values:
            result = kernel.scalar_product(result,value)
            if stats is not None:
                stats.full_block_output_products += 1
        offset += count
        if offset < full:
            # Compose the next chunk's argument shift, without inverting c.
            shift = _power(kernel,gamma,count,stats)
            scaled = _scale(kernel,scaled,shift,stats,construction=False)

    if tail:
        first = kernel.scalar_product(c,_power(kernel,gamma,full,stats))
        if stats is not None:
            stats.tail_initial_argument_products += 1
        for i in range(A):
            current = first
            for j in range(tail):
                factor = (1-current) % kernel.n
                result = kernel.scalar_product(result,factor)
                if stats is not None:
                    stats.tail_factor_subtractions += 1
                    stats.tail_modular_reductions += 1
                    stats.tail_output_products += 1
                if j + 1 < tail:
                    current = kernel.scalar_product(current,v)
                    if stats is not None:
                        stats.tail_argument_products += 1
            if i + 1 < A:
                first = kernel.scalar_product(first,u)
                if stats is not None:
                    stats.tail_argument_products += 1
    return result


def rectangular_value(modulus: int, c: int, u: int, v: int, A: int, B: int, *,
                      stats: RectangleCounts | None = None,
                      kernel_stats: OperationCounts | None = None,
                      geometric_stats: GeometricCounts | None = None) -> int:
    """Fresh-kernel wrapper; this full public call is the measured operation."""
    return rectangular_product(PolynomialKernel(modulus,kernel_stats),c,u,v,A,B,
                               stats=stats,geometric_stats=geometric_stats)


def streamed_rectangular_value(modulus: int, c: int, u: int, v: int,
                              A: int, B: int) -> int:
    """Inlined direct recurrence, same validation, no factor list/early exit.

    For nonempty input, performs AB product updates and AB-1 argument
    updates. Axis order is the supplied order; no roots are precomputed.
    """
    kernel = PolynomialKernel(modulus)
    c, u, v = _validate(kernel,c,u,v,A,B,None)
    if A == 0 or B == 0:
        return 1
    result, first = 1, c
    for i in range(A):
        current = first
        for j in range(B):
            result = result * (1-current) % modulus
            if j + 1 < B:
                current = current * v % modulus
        if i + 1 < A:
            first = first * u % modulus
    return result


def independent_rowwise_value(modulus: int, c: int, u: int, v: int,
                             A: int, B: int, *,
                             stats: RectangleCounts | None = None,
                             kernel_stats: OperationCounts | None = None,
                             geometric_stats: GeometricCounts | None = None,
                             pochhammer_stats: PochhammerCounts | None = None) -> int:
    """Aggregate A independent unchanged q-Pochhammer calls of length B.

    Every row constructs a fresh kernel and polynomial, validates inputs,
    and performs its own geometric setup. The outer call also validates the
    rectangle and charges scalar aggregation/row starts. There is no shared
    polynomial across rows. This control is explicitly independent row-wise
    batching, not an optimized globally shared baseline.
    """
    kernel = PolynomialKernel(modulus,kernel_stats)
    c,u,v = _validate(kernel,c,u,v,A,B,stats)
    if A == 0 or B == 0:
        if stats is not None:
            stats.empty_rectangles += 1
        return 1
    result,current = 1,c
    for i in range(A):
        value = q_pochhammer_value(modulus,current,v,B,stats=pochhammer_stats,
                                   kernel_stats=kernel_stats,
                                   geometric_stats=geometric_stats)
        result = kernel.scalar_product(result,value)
        if stats is not None:
            stats.independent_row_calls += 1
            stats.independent_row_output_products += 1
        if i + 1 < A:
            current = kernel.scalar_product(current,u)
            if stats is not None:
                stats.independent_row_argument_products += 1
    return result

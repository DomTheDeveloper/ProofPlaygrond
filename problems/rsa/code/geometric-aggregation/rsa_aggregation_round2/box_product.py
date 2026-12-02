"""Bounded geometric-box algebra, by Dom the Developer.

Evaluate product(1-c*product(u_i**k_i), 0<=k_i<length_i) modulo N.
All c and u_i may be arbitrary ring values: no unit assumption, inverse,
point-difference division, or factor recovery is used. A zero-dimensional
box has one factor 1-c; a box with a zero length has the empty product 1.

Caps: 2<=N<=2**40, dimension<=3, each axis<=2**20, volume<=2**20.
The unchanged PolynomialKernel builds monic baby/evaluation product trees.
Reversing product(Y-baby_root) gives product(1-baby_root*X) without division.
Monic multipoint evaluation accepts repeated and nonunit points.

At volume V>1, choose the first prefix crossing isqrt(V), split that axis
into length s=floor(isqrt(V)/prefix_volume), batch its full blocks, and
recurse on its remainder strip. Baby degree is <=sqrt(V), giant count is
<=4sqrt(V), and the remainder volume is <V/2. Every point/weight, power,
polynomial, evaluation tree, and recursive strip is constructed inside
the public call. There is no cache and no timing code.

BoxCounts scalar-product categories are included in the kernel's modular
product total. Other local normalization/subtraction counters complement
the kernel. They are arithmetic counters, not all Python instructions.
"""
from __future__ import annotations
from dataclasses import asdict, dataclass
from itertools import islice
from math import isqrt
from pathlib import Path
import sys

_KERNEL_DIRECTORY = Path(__file__).resolve().parent.parent / "evaluator_batch"
if str(_KERNEL_DIRECTORY) not in sys.path:
    sys.path.insert(0,str(_KERNEL_DIRECTORY))
from batch_kernel import OperationCounts, PolynomialKernel

__author__ = "Dom the Developer"
MAX_VOLUME = 1 << 20
MAX_DIMENSIONS = 3


@dataclass
class BoxCounts:
    calls: int = 0
    normalized_arguments: int = 0
    input_integer_bits: int = 0
    input_modular_reductions: int = 0
    input_dimension_products: int = 0
    recursive_nodes: int = 0
    max_depth: int = 0
    max_dimensions: int = 0
    max_volume: int = 0
    empty_boxes: int = 0
    singleton_boxes: int = 0
    singleton_subtractions: int = 0
    singleton_modular_reductions: int = 0
    parameter_square_roots: int = 0
    parameter_divisions: int = 0
    parameter_products: int = 0
    baby_weights: int = 0
    baby_weight_products: int = 0
    giant_points: int = 0
    giant_weight_products: int = 0
    baby_tree_builds: int = 0
    reversed_coefficients: int = 0
    evaluation_chunks: int = 0
    output_products: int = 0
    power_calls: int = 0
    power_exponent_bits: int = 0
    power_products: int = 0
    tail_strips: int = 0
    tail_argument_products: int = 0
    tail_result_products: int = 0
    max_baby_degree: int = 0
    max_giant_count: int = 0
    max_chunk_points: int = 0

    def to_dict(self) -> dict[str,int]:
        return asdict(self)


def _integer(value, label):
    if not isinstance(value,int) or isinstance(value,bool):
        raise TypeError(f'{label} must be an integer.')


def _validate(kernel, c, bases, lengths, stats):
    if not isinstance(kernel,PolynomialKernel):
        raise TypeError('A PolynomialKernel is required.')
    if kernel.degree_cap!=2048:
        raise ValueError('This interface requires degree_cap=2048.')
    if not isinstance(bases,(list,tuple)) or not isinstance(lengths,(list,tuple)):
        raise TypeError('Bases and lengths must be lists or tuples.')
    if len(bases)!=len(lengths) or len(lengths)>MAX_DIMENSIONS:
        raise ValueError('Require matching dimensions, at most three.')
    _integer(c,'c')
    for x in bases: _integer(x,'Base')
    for n in lengths:
        _integer(n,'Axis length')
        if not 0<=n<=MAX_VOLUME:
            raise ValueError('Each axis length must lie in [0,2**20].')
    volume=1
    for n in lengths: volume*=n
    if volume>MAX_VOLUME:
        raise ValueError('Require box volume<=2**20.')
    if stats is not None:
        stats.calls+=1
        stats.normalized_arguments+=1+len(bases)
        stats.input_modular_reductions+=1+len(bases)
        stats.input_integer_bits+=sum(abs(x).bit_length() for x in (c,*bases,*lengths))
        stats.input_dimension_products+=len(lengths)
        stats.max_dimensions=max(stats.max_dimensions,len(lengths))
        stats.max_volume=max(stats.max_volume,volume)
    return c%kernel.n,tuple(x%kernel.n for x in bases),tuple(lengths),volume


def _weights(kernel,bases,lengths,start,stats,*,baby):
    """Enumerate a Cartesian geometric box with exactly volume-1 products.

    This identity applies to positive lengths. The recursion's loop updates
    telescope across dimensions; no precomputed axis-power list is needed.
    """
    def visit(axis,current):
        if axis==len(lengths):
            if stats is not None:
                if baby: stats.baby_weights+=1
                else: stats.giant_points+=1
            yield current
            return
        for k in range(lengths[axis]):
            yield from visit(axis+1,current)
            if k+1<lengths[axis]:
                current=kernel.scalar_product(current,bases[axis])
                if stats is not None:
                    if baby: stats.baby_weight_products+=1
                    else: stats.giant_weight_products+=1
    yield from visit(0,start)


def _power(kernel,base,exponent,stats):
    if stats is not None:
        stats.power_calls+=1
        stats.power_exponent_bits+=exponent.bit_length()
    result=1
    while exponent:
        if exponent&1:
            result=kernel.scalar_product(result,base)
            if stats is not None: stats.power_products+=1
        exponent>>=1
        if exponent:
            base=kernel.scalar_product(base,base)
            if stats is not None: stats.power_products+=1
    return result


def _evaluate_chunks(kernel,poly,points,stats,chunk_limit=2048):
    """Multiply evaluations at arbitrary points using bounded fresh trees."""
    if not 1<=chunk_limit<=kernel.degree_cap:
        raise ValueError('Evaluation chunk exceeds the kernel degree cap.')
    result=1
    iterator=iter(points)
    while True:
        chunk=list(islice(iterator,chunk_limit))
        if not chunk: return result
        values=kernel.multipoint(poly,chunk)
        if stats is not None:
            stats.evaluation_chunks+=1
            stats.max_chunk_points=max(stats.max_chunk_points,len(chunk))
        for value in values:
            result=kernel.scalar_product(result,value)
            if stats is not None: stats.output_products+=1


def _box(kernel,c,bases,lengths,volume,stats,depth):
    if stats is not None:
        stats.recursive_nodes+=1
        stats.max_depth=max(stats.max_depth,depth)
    if volume==0:
        if stats is not None: stats.empty_boxes+=1
        return 1
    if volume==1:
        if stats is not None:
            stats.singleton_boxes+=1
            stats.singleton_subtractions+=1
            stats.singleton_modular_reductions+=1
        return (1-c)%kernel.n
    root=isqrt(volume)
    prefix=1
    for axis,n in enumerate(lengths):
        crossed=prefix*n
        if stats is not None: stats.parameter_products+=1
        if crossed>root: break
        prefix=crossed
    else:
        raise ArithmeticError('A nontrivial box has a crossing axis.')
    block=root//prefix
    full,tail=divmod(n,block)
    suffix=volume//crossed
    degree=prefix*block
    giant_count=full*suffix
    assert 1<=block<n and 1<=degree<=1024 and giant_count<=4096
    if stats is not None:
        stats.parameter_square_roots+=1
        stats.parameter_divisions+=3
        stats.parameter_products+=2
        stats.max_baby_degree=max(stats.max_baby_degree,degree)
        stats.max_giant_count=max(stats.max_giant_count,giant_count)

    baby_lengths=lengths[:axis]+(block,)
    baby_roots=list(_weights(kernel,bases[:axis+1],baby_lengths,c,stats,baby=True))
    assert len(baby_roots)==degree
    baby_tree=kernel.product_tree(baby_roots)
    # Formal coefficient reversal uses no reciprocal of X or a ring value.
    poly=list(reversed(baby_tree.root))
    del baby_roots,baby_tree
    if stats is not None:
        stats.baby_tree_builds+=1
        stats.reversed_coefficients+=len(poly)
    gamma=_power(kernel,bases[axis],block,stats)
    giant_bases=(gamma,)+bases[axis+1:]
    giant_lengths=(full,)+lengths[axis+1:]
    points=_weights(kernel,giant_bases,giant_lengths,1,stats,baby=False)
    result=_evaluate_chunks(kernel,poly,points,stats)

    if tail:
        child_lengths=lengths[:axis]+(tail,)+lengths[axis+1:]
        child_volume=prefix*tail*suffix
        assert 2*child_volume<volume
        shift=_power(kernel,gamma,full,stats)
        child_c=kernel.scalar_product(c,shift)
        if stats is not None:
            stats.parameter_products+=2
            stats.tail_strips+=1
            stats.tail_argument_products+=1
        child=_box(kernel,child_c,bases,child_lengths,child_volume,stats,depth+1)
        result=kernel.scalar_product(result,child)
        if stats is not None: stats.tail_result_products+=1
    return result


def box_product(kernel,c,bases,lengths,*,stats=None):
    """Exact bounded box product; all dependent construction is inside."""
    c,bases,lengths,volume=_validate(kernel,c,bases,lengths,stats)
    return _box(kernel,c,bases,lengths,volume,stats,0)


def box_value(modulus,c,bases,lengths,*,stats=None,kernel_stats=None):
    """Construct a fresh kernel and evaluate a box of at most three axes."""
    return box_product(PolynomialKernel(modulus,kernel_stats),c,bases,lengths,stats=stats)

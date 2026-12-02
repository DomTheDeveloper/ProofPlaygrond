"""Enumerate a finite prefix of an extensible integer expression language."""
from dataclasses import dataclass
from math import gcd, isqrt
import operator

from .data import write_rows


@dataclass(frozen=True)
class Term:
    formula: str
    value: int
    inputs: frozenset[str]
    degree: int  # An O(b^degree) bound for evaluating this fixed term.


# For each fixed tree all intermediate results have O(b) bits. Multiplicative
# constants can depend on the tree. prime(k) has no such bound and is kept
# in the separately costed OEIS examples.
UNARY = (("parity", lambda x: x & 1, 0), ("isqrt", isqrt, 3), ("square", lambda x: x*x, 2))
BINARY = (("+", operator.add, 1), ("*", operator.mul, 2), ("xor", operator.xor, 1), ("gcd", gcd, 3))


def terms_by_size(n, p, q, max_nodes):
    atoms = [Term(name, value, frozenset((name,)), 1) for name, value in (("N", n), ("p", p), ("q", q))]
    atoms += [Term(str(value), value, frozenset(), 0) for value in (0, 1)]
    layers = {1: atoms}
    yield 1, atoms
    for size in range(2, max_nodes+1):
        layer = [Term(f"{op}({child.formula})", fn(child.value), child.inputs, max(cost, child.degree))
                 for child in layers[size-1] for op, fn, cost in UNARY]
        for left_size in range(1, size-1):
            for left in layers[left_size]:
                for right in layers[size-1-left_size]:
                    for op, fn, cost in BINARY:
                        layer.append(Term(f"{op}({left.formula},{right.formula})", fn(left.value, right.value),
                                          left.inputs | right.inputs, max(cost, left.degree, right.degree)))
        layers[size] = layer
        yield size, layer


def write_grammar(out):
    rows = []
    for size, layer in terms_by_size(143, 13, 11, 3):
        for term in layer:
            supplied = ",".join(v for v in ("N", "p", "q") if v in term.inputs) or "none"
            rows.append(dict(nodes=size, expression=term.formula, syntactic_inputs=supplied,
                             value_at_13_11=term.value, fixed_expression_bit_bound=("O(1)", "O(b)", "O(b^2)", "O(b^3)")[term.degree]))
    write_rows(out/"expression-grammar.csv", rows)

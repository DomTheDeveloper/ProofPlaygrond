"""Bounded-degree coefficients and minors for supplied box polynomials.

This module performs abstract integer polynomial arithmetic.  It does not
construct full width-H polynomials or process integer-factor recovery inputs.
"""

from dataclasses import dataclass


def _positive_integer(value, name):
    if isinstance(value, bool) or not isinstance(value, int) or value < 1:
        raise ValueError(f'{name} must be a positive integer')


def _pascal(limit):
    rows = [[1]]
    for n in range(1, limit + 1):
        previous = rows[-1]
        rows.append([1] + [previous[j - 1] + previous[j]
                           for j in range(1, n)] + [1])
    return rows


def _coefficient(width, order, degree, choose):
    if degree < 0:
        return 0
    return sum((-1)**t * choose[order][t]
               * choose[order + degree - width*t - 1][order - 1]
               for t in range(min(order, degree // width) + 1))


def box_coefficient(width, order, degree):
    """Return [z**degree] (1+z+...+z**(width-1))**order exactly.

    The width is saturated before coefficient arithmetic.  A negative degree
    returns zero; no list indexed by the unsaturated width is constructed.
    """
    _positive_integer(width, 'width')
    _positive_integer(order, 'order')
    if isinstance(degree, bool) or not isinstance(degree, int):
        raise ValueError('degree must be an integer')
    if degree < 0:
        return 0
    width = min(width, degree + 1)
    choose = _pascal(order + degree)
    return _coefficient(width, order, degree, choose)


@dataclass(frozen=True)
class BoxMinor:
    width: int
    order: int
    matrix: tuple
    weights: tuple

    def denominator_specification(self):
        """A compact exact specification, without expanding integer powers."""
        return {'plus_base': self.width + 1, 'minus_base': self.width,
                'first_order': self.order, 'last_order': 2*self.order - 1,
                'coordinate_order': 'all plus orders, then all minus orders'}

    def materialize_denominators(self):
        """Optional: pay for the actual power encodings only when requested."""
        result = []
        for base in (self.width + 1, self.width):
            value = 1
            for k in range(1, 2*self.order):
                value *= base
                if k >= self.order:
                    result.append(value)
        return tuple(result)


def construct_box_minor(width, order):
    """Construct the 2r-by-2r complementary-width minor and integer weights.

    width=H and order=r.  Only coefficients of degrees 0,...,2r-1 are used.
    Top rows are B_(H+1)**k; bottom rows are z**k B_H**k, for r<=k<2r.
    """
    _positive_integer(width, 'width')
    _positive_integer(order, 'order')
    r = order
    degree = 2*r - 1
    # All later loop bounds and binomial arguments depend on r, not H.
    plus_width = min(width + 1, degree + 1)
    minus_width = min(width, degree + 1)
    choose = _pascal(4*r)
    orders = range(r, 2*r)
    top = [tuple(_coefficient(plus_width, k, j, choose)
                 for j in range(2*r)) for k in orders]
    bottom = [tuple(_coefficient(minus_width, k, j-k, choose)
                    for j in range(2*r)) for k in orders]
    coefficients = tuple((-1)**(k-r) * choose[2*r-1][k]
                         * choose[k-1][r-1] for k in orders)
    weights = coefficients + tuple((-1)**k * c
                                   for k, c in zip(orders, coefficients))
    return BoxMinor(width, r, tuple(top + bottom), weights)


def verify_minor_structure(minor):
    """Check det(A)=1 by block differences, and w*A=e_0, exactly.

    This verifies the algebraic properties of the supplied matrix.  It does
    not verify the provenance of any numerical observations.
    """
    r = minor.order
    A, w = minor.matrix, minor.weights
    if len(A) != 2*r or len(w) != 2*r or any(len(row) != 2*r for row in A):
        return False
    for i in range(r):
        if any(A[r+i][j] for j in range(r)):
            return False
        if A[r+i][r+i] != 1 or any(A[r+i][r+j] for j in range(i)):
            return False
    # Column j is a polynomial in the consecutive row index with j-th
    # difference 1 and all higher differences 0.  The row transform has
    # determinant 1, making this block unit triangular.
    for j in range(r):
        values = [A[i][j] for i in range(r)]
        for difference_order in range(r):
            if difference_order == j and values[0] != 1:
                return False
            if difference_order > j and values[0] != 0:
                return False
            values = [b-a for a, b in zip(values, values[1:])]
    return all(sum(w[i]*A[i][j] for i in range(2*r)) == int(j == 0)
               for j in range(2*r))

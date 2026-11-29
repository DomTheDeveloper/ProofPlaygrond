"""Check the mixed-difference theorem against integer lattice counts. Python 3."""
from fractions import Fraction
from itertools import combinations
from math import factorial, prod


def sphere_table(limit):
    # Adding one coordinate multiplies a row by (1+x)/(1-x).
    previous = [1] + [0] * (2 * limit)
    table = {}
    for dimension in range(1, 2 * limit + 1):
        row = [1]
        for radius in range(1, 2 * limit + 1):
            row.append(row[-1] + previous[radius] + previous[radius - 1])
        if dimension % 2 == 0:
            u = dimension // 2
            for v in range(1, limit + 1):
                table[u, v] = Fraction(row[2*v], 8*u*u*v)
        previous = row
    return table


def expansion(u, v):
    return sum(
        Fraction(2**(4*j - 3), factorial(2*j) * factorial(2*j - 1))
        * prod((u*u - r*r) * (v*v - r*r) for r in range(1, j))
        for j in range(1, min(u, v) + 1)
    )


def check(limit):
    values = sphere_table(limit)
    for (u, v), value in values.items():
        if expansion(u, v) != value:
            raise ArithmeticError(("expansion", u, v))
    pairs = list(combinations(range(1, limit + 1), 2))
    for a, u in pairs:
        for b, v in pairs:
            difference = values[u, v] - values[a, v] - values[u, b] + values[a, b]
            quotient = difference / ((u*u - a*a) * (v*v - b*b))
            if quotient.denominator % 2 == 0 or quotient.numerator % 4 != 2:
                raise ArithmeticError(("congruence", a, u, b, v, quotient))
    print(f"{len(values)} exact expansions and {len(pairs)**2} mixed differences passed.")


if __name__ == "__main__":
    check(32)

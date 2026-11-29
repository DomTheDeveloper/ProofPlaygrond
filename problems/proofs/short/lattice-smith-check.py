"""Run with Python 3 and SymPy. Compute Smith forms directly from sphere counts."""
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form


def spheres(n):
    # Adding one coordinate multiplies the generating function by (1+x)/(1-x).
    rows = [[1] + [0] * n]
    for _ in range(n):
        previous = rows[-1]
        row = [1]
        for d in range(1, n + 1):
            row.append(previous[d] + previous[d - 1] + row[-1])
        rows.append(row)
    return rows


def check(limit):
    counts = spheres(2 * limit)
    tested = 0
    for height in range(1, limit + 1):
        for width in range(1, limit + 1):
            for first_h, first_d, c in [(1, 0, 1), (1, 1, 2), (2, 1, 4), (2, 2, 8)]:
                block = Matrix(height, width, lambda i, j: counts[first_h + 2*i][first_d + 2*j])
                actual = smith_normal_form(block, domain=ZZ)
                want = Matrix(height, width, lambda i, j: c * 16**i if i == j else 0)
                if actual.applyfunc(abs) != want:
                    raise AssertionError((height, width, first_h, first_d, actual, want))
                tested += 1
    print(f"{tested} Smith forms verified by integer matrix reduction.")


if __name__ == "__main__":
    check(12)

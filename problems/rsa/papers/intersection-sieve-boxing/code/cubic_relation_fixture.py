"""Two independent factor-class cuts from explicit cubic number-field squares."""

from math import gcd, isqrt


def mul_in_order(left, right):
    """Multiply coefficient triples in Z[t]/(t^3-t-1)."""
    coefficients = [0] * 5
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] += a * b
    for k in (4, 3):
        coefficients[k - 2] += coefficients[k]
        coefficients[k - 3] += coefficients[k]
    return tuple(coefficients[:3])


def square_status(residue, prime):
    return pow(residue % prime, (prime - 1) // 2, prime) == 1


def verify_cubic():
    n, m = 511919, 80
    assert m**3 - m - 1 == n
    # t + c has norm -f(-c) = c^3-c+1 in this cubic order.
    shifts = (0, 1, 5)
    assert tuple(c**3 - c + 1 for c in shifts) == (1, 1, 121)
    assert tuple(m + c for c in shifts) == (80, 81, 85)

    # (shift1, shift2, algebraic root coefficients, rational class D, rational V)
    rows = [(0, 1, (0, 0, 1), 5, 36), (0, 5, (-2, -2, 1), 17, 20),
            (1, 5, (-1, 1, 2), 85, 9)]
    for a, b, root, d, v in rows:
        assert mul_in_order(root, root) == mul_in_order((a, 1, 0), (b, 1, 0))
        assert (m+a)*(m+b) == d*v*v
        u = sum(c * m**i for i, c in enumerate(root))
        assert (u*u - d*v*v) % n == 0 and gcd(d*u*v, n) == 1
        print(f"D={d} U={u} V={v}")
    # 5 and 17 are 1 modulo 4, so reciprocity converts the local constraints
    # into quadratic-residue conditions for the candidate prime modulo 5 and 17.
    residues = {x for x in range(85) if gcd(x, 85) == 1}
    assert len(residues) == 64
    c5 = {x for x in residues if square_status(x, 5)}
    c17 = {x for x in residues if square_status(x, 17)}
    c85 = {x for x in residues if square_status(x, 5) == square_status(x, 17)}
    assert len(c5) == len(c17) == len(c85) == 32
    assert len(c5 & c17) == len(c5 & c17 & c85) == 16
    assert all(n * pow(x, -1, 85) % 85 in c5 & c17 for x in c5 & c17)
    print("unit residues after no tag, D=5, D=5+17, D=5+17+85:", 64, 32, 16, 16)
    assert {41, 43} & c5 == {41} and {41, 43} & c17 == {43}
    return c5, c17


def complete_class_five(n=511919, m=80):
    """Search cubic squares alpha*(h+k*alpha) for another class-five root.

    For gamma=a+b*alpha+c*alpha^2, its square has constant term a^2+2bc.
    Solving b=-a^2/(2c) makes it a product of the desired two linear forms.
    The cross gcd compares to the first class-five relation in verify_cubic.
    """
    pairs = forms = hits = 0
    for c in range(1, 26):
        for a in range(-25, 26):
            pairs += 1
            if a*a % (2*c):
                continue
            b = -(a*a // (2*c))
            if abs(b) > 25 or gcd(abs(a), gcd(abs(b), c)) != 1:
                continue
            forms += 1
            zero, h, k = mul_in_order((a, b, c), (a, b, c))
            assert zero == 0
            value = m * (h + k*m)
            if value <= 0 or value % 5:
                continue
            v = isqrt(value // 5)
            if 5*v*v != value or gcd(n, v) != 1:
                continue
            hits += 1
            u = a + b*m + c*m*m
            assert (u*u - 5*v*v) % n == 0
            g = gcd(36*u - 6400*v, n)
            if 1 < g < n:
                other = gcd(36*u + 6400*v, n)
                assert g * other == n
                print("partial class match:", (a, b, c), (h, k), (u, v))
                print("coefficient pairs, primitive forms, class hits:", pairs, forms, hits)
                print("mixed-sign gcds:", g, other)
                return g, other
    raise ValueError("no mixed sign within the coefficient search")


def complete_by_offsets(n=511919):
    """Independent small search for the same class using rational offsets."""
    for k in range(1, 12):
        for v in range(1, 3):
            value = k*n + 5*v*v
            u = isqrt(value)
            if u*u == value:
                g = gcd(36*u - 6400*v, n)
                if 1 < g < n:
                    print("rational offset match (k,v,u) and tests:", (k, v, u), 2*(k-1)+v)
                    return g, n//g
    raise ValueError("no mixed sign within the offset search")


if __name__ == "__main__":
    verify_cubic()
    assert complete_class_five() == complete_by_offsets()

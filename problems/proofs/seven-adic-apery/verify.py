"""Exact Cartier-section certificate for A362728 at seven. Dom the Developer."""
from collections import defaultdict
from functools import cache
from math import comb, factorial

P = 7
MOD = P**4
# Atom (i,u,v,s) denotes n^i CT[X^u Y^v L^(n+s)]; negative powers
# contribute zero. Vectors and symmetric tensors have coefficients mod 2401.
Q = {(0, -1): 1, (0, 0): 1, (1, -1): 1, (1, 0): 1}


def add(vector, key, value):
    value = (vector.get(key, 0) + value) % MOD
    if value:
        vector[key] = value
    else:
        vector.pop(key, None)


def polynomial_product(left, right):
    result = defaultdict(int)
    for (a, b), x in left.items():
        for (c, d), y in right.items():
            result[a + c, b + d] += x * y
    return dict(result)


def polynomial_powers(base, degree):
    result = [{(0, 0): 1}]
    for _ in range(degree):
        result.append(polynomial_product(result[-1], base))
    return result


L = polynomial_product(Q, {(0, 0): 1, (-1, 0): 1, (-1, 1): 1})
powers = polynomial_powers(L, P)
difference = powers[P].copy()
for (u, v), coefficient in L.items():
    difference[P*u, P*v] -= coefficient
assert all(value % P == 0 for value in difference.values())
error_powers = polynomial_powers({k: v // P for k, v in difference.items()}, 3)
blocks = [[polynomial_product(powers[r], term) for term in error_powers]
          for r in range(P)]


def product_linear(poly, constant, linear):
    result = [0] * (len(poly) + 1)
    for i, value in enumerate(poly):
        result[i] += constant * value
        result[i+1] += linear * value
    return result


@cache
def atom_section(atom, digit):
    i, u, v, s = atom
    q, r = divmod(s + digit, P)
    poly = [1]
    for _ in range(i):
        poly = product_linear(poly, digit, P)
    result = {}
    for h in range(4):
        weight = P**h * pow(factorial(h), -1, MOD)
        for (x, y), coefficient in blocks[r][h].items():
            if (x+u) % P or (y+v) % P:
                continue
            for j, multiplier in enumerate(poly):
                add(result, (j, (x+u)//P, (y+v)//P, q-h),
                    weight * multiplier * coefficient)
        poly = product_linear(poly, q-h, 1)
    return result


def section(vector, digit):
    result = {}
    for atom, coefficient in vector.items():
        for new_atom, value in atom_section(atom, digit).items():
            add(result, new_atom, coefficient * value)
    return result


def shift_back(vector):
    result = {}
    for (i, u, v, s), value in vector.items():
        for j in range(i+1):
            add(result, (j, u, v, s-1), value * comb(i, j) * (-1)**(i-j))
    return result


def convolution(out, left, right, weight):
    for a, x in left.items():
        for b, y in right.items():
            add(out, tuple(sorted((a, b))), weight*x*y)


def reduced(vector, modulus):
    return {k: v % modulus for k, v in vector.items() if v % modulus}


def certificate():
    seed = {(0, u, v, -1): coefficient for (u, v), coefficient in Q.items()}
    diff = section(seed, 0)
    for k, v in seed.items():
        add(diff, k, -v)

    def two_digits(r):
        return section(section(seed, r % P), r // P)

    first, quadratic, linear = {}, {}, {}
    for r in range(1, P):
        right = shift_back(section(seed, P-r))
        convolution(first, section(seed, r), right, -pow(r, -2, P))
        convolution(linear, section(diff, r), right, -2 * pow(r, -2, P))
    for r in range(1, P**2):
        if r % P:
            convolution(quadratic, two_digits(r), shift_back(two_digits(P**2-r)),
                        -P**2 * pow(r, -2, P**2))
    key = ((0, 0, 0, -1), (0, 0, 0, 0))
    assert reduced(first, P) == {}
    assert quadratic == {key: 1029}
    assert linear == {key: 1372}
    assert (1029 + 1372) % MOD == 0
    return first, quadratic, linear


if __name__ == '__main__':
    certificate()
    print('First tensor vanishes mod 7. Second tensors: 1029 and 1372 on the same atom pair; sum 0 mod 2401.')

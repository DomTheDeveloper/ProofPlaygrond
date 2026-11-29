from itertools import product
from fractions import Fraction

from sympy import isprime


def prime_with_digits(residue, width_low, prefix):
    width = width_low + 12
    low = prefix << (width - 3)
    high = (prefix + 1) << (width - 3)
    for value in range(low + residue, high, 1 << width_low):
        if isprime(value):
            assert value.bit_length() == width and value < (1 << 64)
            return value
    raise ValueError((residue, width_low, prefix))


def bit(value, index):
    return (value >> index) & 1


def check_relaxed_multiplier():
    n, candidate = 437, 17
    p = [Fraction(i, 17) for i in (17, 6, 14, 10, 17)]
    carries = [Fraction(i, 17) for i in (0, 0, 3, 0, 5, 11, 0, 7, 0, 0, 0)]
    assert all(0 <= digit <= 1 for digit in p)
    assert all(0 <= carry <= 5 for carry in carries)
    for k in range(10):
        total = sum(p[j] for j in range(5) if k - j in (0, 4))
        assert total + carries[k] == bit(n, k) + 2*carries[k+1]
    assert candidate * sum(v*(2**j) for j, v in enumerate(p)) == n
    assert n % candidate == 12 and n == 19*23


def check_correlation(r):
    stride = r + 1
    low = stride**2
    words = list(product((0, 1), repeat=r))
    p = {x: prime_with_digits(1 + sum(v << i for i, v in enumerate(x, 1)), low, 7)
         for x in words}
    q = {y: prime_with_digits(1 + sum(v << (stride*j) for j, v in enumerate(y, 1)), low, 6)
         for y in words}
    for x, y in product(words, repeat=2):
        n = p[x] * q[y]
        assert n.bit_length() == 2 * (low + 12) and p[x] > q[y]
        z = [[bit(n, i + stride*j) for j in range(1, r+1)] for i in range(1, r+1)]
        assert z == [[a * b for b in y] for a in x]
        slack = sum(x[i] + y[i] - 2*z[i][i] for i in range(r))
        assert slack == sum(a != b for a, b in zip(x, y))
        assert (slack == 0) == (x == y)
    return len(words)**2


def check_exact_cover():
    m = r = 3
    digit_size = (r+1).bit_length()
    base = 1 << digit_size
    slots = [(i+1)*(r+1) for i in range(m)]
    width_low = (slots[-1]+1)*digit_size
    words = list(product((0, 1), repeat=r))
    first = {x: prime_with_digits(1 + sum(v * base**j for j, v in enumerate(x, 1)), width_low, 7)
             for x in words}
    cases, yes_graphs, yes_pairs = 0, 0, 0
    for matrix in product((0, 1), repeat=m*r):
        q_low = 1 + sum(matrix[i*r+j] * base**(slots[i]-j-1) for i in range(m) for j in range(r))
        q = prime_with_digits(q_low, width_low, 6)
        found = False
        for x in words:
            n = first[x] * q
            assert first[x] > q and n.bit_length() == 2 * (width_low+12)
            counts = [sum(x[j] * matrix[i*r+j] for j in range(r)) for i in range(m)]
            actual_digits = [(n // (base**k)) % base for k in slots]
            assert counts == actual_digits
            satisfies = actual_digits == [1]*m
            assert satisfies == all(c == 1 for c in counts)
            h = width_low + 2
            p_low = 1 + sum(v * base**j for j, v in enumerate(x, 1))
            multiplicand, multiplier = (1 << h) + p_low, (1 << h) + q_low
            partials = [multiplicand * bit(multiplier, j) for j in range(h+1)]
            assert all(val == 0 or val.bit_length() == h+1 for val in partials)
            restored = sum(val << j for j, val in enumerate(partials))
            assert restored == multiplicand*multiplier and restored.bit_length() == 2*h+1
            assert [(restored // (base**k)) % base for k in slots] == counts
            cases += 1
            yes_pairs += satisfies
            found |= satisfies
        yes_graphs += found
    return cases, yes_graphs, yes_pairs


def check_uniqueness_encoding():
    bits = (0, 1)
    for table in range(256):
        def predicate(x, y, z):
            return bool(bit(table, 4*x + 2*y + z))

        expected = any(all(any(predicate(x, y, z) for z in bits) for y in bits) for x in bits)

        def inner(x, y, a, z, b):
            return ((not a or b) and (not a or not y) and (not b or not z)
                    and (predicate(x, y, z) or a or b))

        def middle(x, y, a):
            return sum(inner(x, y, a, z, b) for z, b in product(bits, repeat=2)) == 1

        actual = any(sum(middle(x, y, a) for y, a in product(bits, repeat=2)) == 1 for x in bits)
        assert actual == expected
    return 256


if __name__ == '__main__':
    check_relaxed_multiplier()
    print("Fixed-product relaxation: 10 column identities checked exactly.")
    counts = [check_correlation(r) for r in range(1, 7)]
    print("Correlation checks per r:", counts, "total:", sum(counts))
    print("Exact-cover checks per construction (primes and fixed multiplier),"
          " matrices with an exact cover, accepting pairs:", check_exact_cover())
    print("Three-block quantified truth tables:", check_uniqueness_encoding())

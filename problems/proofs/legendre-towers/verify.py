"""Exact symbolic Gamma calculation and independent integer checks. Python 3.9+."""
from collections import Counter
from functools import lru_cache
from math import comb

GAMMA = {(1,): -1, (2,): 2, (1, 1): -1, (1, 2): 3, (2, 1): -3}


@lru_cache(None)
def shuffle(a, b):
    """Order-preserving interleavings of two integration words, with multiplicities."""
    if not a or not b:
        return Counter({a + b: 1})
    result = Counter()
    for word, count in shuffle(a[1:], b).items():
        result[a[:1] + word] += count
    for word, count in shuffle(a, b[1:]).items():
        result[b[:1] + word] += count
    return result


def letters(exponents):
    return ''.join('0' * (e - 1) + '1' for e in reversed(exponents))


def exponents(word):
    return tuple(len(block) + 1 for block in reversed(word.split('1')[:-1]))


def multiply(a, b):
    product = Counter()
    for u, c in a.items():
        for v, d in b.items():
            if u.count('1') + v.count('1') <= 3:
                for word, count in shuffle(u, v).items():
                    product[word] += c * d * count
    return product


def gamma(word):
    return GAMMA.get(word, 0)


def gamma_moment(j, sign):
    phi = Counter()
    for h in range(3):
        for e, c in [(1, 1), (2, sign)]:
            phi[letters((2,) * h + (e,))] += (-1) ** h * c
    power = Counter({'': 1})
    for _ in range(j):
        power = multiply(power, phi)
    endpoint = interior = 0
    for word, c in power.items():
        *prefix, e = exponents(word)
        prefix = tuple(prefix)
        endpoint += c * gamma(prefix)
        # Q(k) = 1 - H_k(1) + ... .  Interior summation appends a letter,
        # so only the empty and one-letter intermediate prefixes can survive.
        # H_k(a) H_k(1) contributes H_k(a+1) as its one-letter part.
        Q = Counter({prefix: 1})
        if not prefix:
            Q[(1,)] -= 1
        elif len(prefix) == 1:
            Q[(prefix[0] + 1,)] -= 1
        for v, m in Q.items():
            if sign == 1:
                interior += c * m * gamma(v + (e + 1,))
            else:
                interior += c * m * (gamma(v + (e,)) - gamma(v + (e + 1,)))
    if sign == 1:
        factor = (-1) ** (j + 1)
        return factor * endpoint, factor * interior
    return 0, interior


def moments(n, count, modulus):
    """Direct coefficient extraction from the binomial definition, without words."""
    weights = [comb(n, k) % modulus for k in range(n + 1)]
    x = [0] + [(weights[k] * comb(n + k, k)) % modulus for k in range(1, n + 1)]
    power = [1] + [0] * n
    out = []
    for j in range(1, count + 1):
        power = [sum(power[t] * x[k-t] for t in range(j-1, k)) % modulus
                 for k in range(n + 1)]
        out.append(sum(a * b for a, b in zip(power, weights)) % modulus)
    return out


def legendre_row(n, row, modulus):
    """Truncated polynomial powering, using a reciprocal for negative rows."""
    weights = [comb(n, k) % modulus for k in range(n + 1)]
    base = [w * comb(n + k, k) % modulus for k, w in enumerate(weights)]

    def product(a, b):
        return [sum(a[k-i] * b[i] for i in range(k+1)) % modulus for k in range(n+1)]

    if row < 0:
        inv = [1]
        for k in range(1, n+1):
            inv.append(-sum(base[j] * inv[k-j] for j in range(1,k+1)) % modulus)
        base, row = inv, -row
    out = [1] + [0] * n
    while row:
        if row % 2:
            out = product(out, base)
        row //= 2
        if row:
            base = product(base, base)
    return sum(a * b for a, b in zip(out, weights)) % modulus


def main():
    rows = [(j, gamma_moment(j, 1), gamma_moment(j, -1)) for j in range(1, 5)]
    print('moment, unshifted (endpoint, interior), shifted (endpoint, interior)')
    for row in rows:
        print(*row)
    assert [sum(u) for _, u, _ in rows] == [-5, -4, -6, 0]
    assert [sum(v) for _, _, v in rows] == [5, -8, 0, 0]
    for p, r in [(7,1), (11,1), (13,1), (7,2), (11,2), (13,2), (7,3)]:
        n, m = p**r, p**(r-1)
        mod = p**(5 if r == 1 else 3*r+3)
        defect = n * sum(pow(k, -1, mod) for k in range(1, n) if k % p) % mod
        for shift, coefficients in [(0, [5,4,6]), (1, [-5,8,0])]:
            hi = moments(n-shift, 8, mod)
            lo = moments(m-shift, 8, mod)
            for a, b, c in zip(hi, lo, coefficients + [0]*5):
                assert (a-b-c*defect) % mod == 0, (p,r,shift)
        for row in [-7, -1, 5, 19]:
            for shift, c in [(0, row*(row**2-row+5)), (1, row*(4*row-9))]:
                hi = legendre_row(n-shift, row, mod)
                lo = legendre_row(m-shift, row, mod)
                assert (hi-lo-c*defect) % mod == 0, (p,r,row,shift)
        print('moments 1 through 8 and rows -7, -1, 5, 19 passed',p,r)


if __name__ == '__main__':
    main()

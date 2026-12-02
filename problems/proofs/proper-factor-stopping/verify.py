"""Finite arithmetic checks for the proper-factor iteration. Python 3 standard library."""
from math import isqrt


def verify(bound):
    divisor_sums = [0] * (2 * bound + 1)
    for d in range(1, 2 * bound + 1):
        for multiple in range(d, 2 * bound + 1, d):
            divisor_sums[multiple] += d
    lifetime = [0] * (bound + 1)
    first = {0: 1}
    for n in range(3, bound + 1):
        y = 4 * n + 1 - divisor_sums[2 * n]
        assert y <= n - 2
        lifetime[n] = 1 + lifetime[max(0, y)]
        first.setdefault(lifetime[n], n)
        assert lifetime[n] <= 2 * (n.bit_length() - 1) + 1
        odd_part = n // (n & -n)
        special = isqrt(odd_part) ** 2 == odd_part
        if n % 2 and not special:
            assert lifetime[n] <= 3
        if y > 2 and n % 2 == 0:
            assert 2*y <= n
        if lifetime[n] >= 5 and not special:
            assert n % 2 == 0 and y % 2 == 1
            assert isqrt(y) ** 2 == y and y % 3 != 0
        if n % 3 == 0 and n > 3:
            assert y <= 0
    assert [first[t] for t in range(5)] == [1, 3, 5, 7, 26]
    print(f'All {bound:,} positive starters checked. First starters: {sorted(first.items())}')


if __name__ == '__main__':
    verify(250_000)

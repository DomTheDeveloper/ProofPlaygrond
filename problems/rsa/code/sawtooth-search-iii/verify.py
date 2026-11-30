"""Independent small-input checks, run with python3 verify.py."""

from math import isqrt
from sampling import variance_and_energy
from class_moments import getPairs, moments, six_hurwitz


def main():
    assert [six_hurwitz(d) for d in (3, 4, 7, 12, 16)] == [2, 3, 6, 8, 9]
    count = 0
    for n in range(2, 501):
        if isqrt(n)**2 == n:
            continue
        divisors = [d for d in range(1, n + 1) if n % d == 0]
        totals = moments(n)
        assert totals.u == sum(max(d, n // d) for d in divisors)
        assert totals.v == sum(min(d, n // d)**3 for d in divisors)
        # Exclude prime cubes, which also have four divisors.
        if len(divisors) == 4 and divisors[2] != divisors[1]**2:
            _, q, p, _ = divisors
            assert getPairs(n) == (p, q)
            for row in (p-1, p, p+1):
                assert totals.compare_row(n, row) == (p > row) - (p < row)
            v, uniform, optimal, energy = variance_and_energy(n)
            assert v == totals.v
            assert energy == n*n*totals.u - n*v - 2*(1+q**5)
            assert uniform >= optimal >= 0
            if n >= 100:
                assert 8*optimal >= n**4
            count += n % 2
    assert count == 93
    print("All nonsquares from 2 through 500 passed, including 93 odd distinct-prime semiprimes.")


if __name__ == "__main__":
    main()

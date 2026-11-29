"""Certify leading-width thresholds with rational arithmetic and check the wire-order optimizer."""

from fractions import Fraction
from itertools import permutations
from pathlib import Path
from random import Random
from subprocess import PIPE, run
from sys import argv

from wire_profile import grouped_widths, order_profile


def check_root_envelope():
    A = Fraction(2187, 256)
    for k in (Fraction(1,3), 1, 2, 3, 4, 5, 6, 1000):
        k = Fraction(k)
        a = 9*k/4
        for y in (Fraction(0), a/2, a, a+1, 10*a):
            gap = y**4/k + A*k**3 - 3*y**3
            assert gap == (y-a)**2 * (3*y**2+2*a*y+a**2)/(3*k)
            assert gap >= 0 and (gap == 0) == (y == a)
    print("All-root prefactor identity and its equality case checked exactly on rational inputs.")


def leading_intervals():
    scale = 100_000
    rho_low, rho_high = (Fraction(x, scale) for x in (90_061, 90_062))
    # rho = log2(1792)/12. Integer power comparisons certify both endpoints.
    assert (1 << (12 * 90_061)) < 1792**scale < (1 << (12 * 90_062))
    k0 = 48
    g0 = 3*k0**8
    k1 = g0**2
    delta = Fraction(1, k0) + Fraction(1, g0)
    # For j >= 1, K_j >= K_1^j, G_j >= K_j. The sum of relative corrections
    # in the tail is <= s. Expanding the product bounds it by 1/(1-s).
    s = 2/(rho_low*(k1-1))
    assert 0 < s < 1
    tail = 1/(1-s)

    def interval(r):
        if r == 0:
            return Fraction(1), Fraction(1)
        return ((rho_low+delta)*rho_low**(r-1),
                (rho_high+delta)*rho_high**(r-1)*tail)

    for k in (2, 3, 4, 5, 6, 7, 8, 12, 24, 100, 1_000, 1_000_000):
        r = 0
        while k*interval(r)[1] > 1:
            r += 1
        assert k*interval(r-1)[0] > 1
        print(f"1/{k}: first leading-width bound <= reciprocal is round {r}")


def cpp_profile(graph, exe):
    rows = [str(len(graph)), *(" ".join(map(str,r)) for r in graph)]
    result = run([str(exe)], input="\n".join(rows)+"\n", text=True,
                 check=True, stdout=PIPE)
    fields = dict(line.split(" ", 1) for line in result.stdout.splitlines())
    order = list(map(int, fields["order"].split()))
    answer = int(fields["work"]), int(fields["space"])
    assert order_profile(graph, order)[0] == answer[0]
    return answer


def check_orders(exe):
    rng = Random(132231)
    for n in range(1, 8):
        for _ in range(3):
            graph = [[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i):
                    graph[i][j] = graph[j][i] = rng.randrange(5)
            scores = [order_profile(graph, order)[:2] for order in permutations(range(n))]
            assert cpp_profile(graph, exe) == (min(s[0] for s in scores), min(s[1] for s in scores))
    print("Subset dynamic programming matched exhaustive orders on 21 weighted graphs.")
    graph, counts = grouped_widths()
    assert (counts['internal'], counts['crossing'], counts['live_width']) == (292,987,506331)
    work, space = cpp_profile(graph, exe)
    assert (work, space) == (549,493)
    print(f"2048-bit network: {work} native wires per largest optimal linear update,"
          f" {space} per largest separately optimized cut.")
    print(f"These widths are {work*counts['wire_bits']:,} and {space*counts['wire_bits']:,} bits.")


if __name__ == "__main__":
    check_root_envelope()
    leading_intervals()
    if len(argv) == 2:
        check_orders(Path(argv[1]).resolve())

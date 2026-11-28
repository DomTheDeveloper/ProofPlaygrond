"""Replay the complete least-prime-641 A245211 certificate."""

from itertools import combinations
from math import gcd, isqrt, prod
import multiprocessing as mp
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "least-prime-619"
sys.path.insert(0, str(PREVIOUS))

from check_fixed_points import verify
from search_fixed_points import examine, prime, term


CERTIFICATES = (
    (45492953854981, (2, 2, 3, 5, 3373, 7949, 28279), 6),
    (1618334401, (2, 2, 2, 2, 2, 2, 3, 5, 5, 337153), 7),
    (35603356823, (2, 11, 1618334401), 5),
    (1993787982089, (2, 2, 2, 7, 35603356823), 3),
    (405606904123581911837,
     (2, 2, 37, 83, 16561, 1993787982089), 2),
    (77650273, (2, 2, 2, 2, 2, 3, 3, 3, 7, 37, 347), 10),
    (2009054321, (2, 2, 2, 2, 5, 7, 13, 275969), 6),
    (4018108643, (2, 2009054321), 2),
    (99906253299553,
     (2, 2, 2, 2, 2, 3, 7, 37, 4018108643), 10),
    (12439193733959498699877229462313,
     (2, 2, 2, 11, 11, 127, 77650273, 13043, 99906253299553), 3),
    (108752344354469244640695983798386568219079488950782118998969426569810266858349,
     (2, 2, 421, 2671, 105337, 45492953854981,
      405606904123581911837, 12439193733959498699877229462313), 2),
    (70203389544372702443958150170628941261490475077438633136261259748589816167858733720250267,
     (2, 149, 173, 389, 32189,
      108752344354469244640695983798386568219079488950782118998969426569810266858349), 2),
    (289697693504128207776006697304379205714286217970863177269016392293923916988908793873807768199455909,
     (2, 2, 7, 7, 1187, 17737,
      70203389544372702443958150170628941261490475077438633136261259748589816167858733720250267), 2),
    (11768833, (2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 1277), 10),
    (3289493, (2, 2, 193, 4261), 2),
    (6578987, (2, 3289493), 2),
    (406956308384770777,
     (2, 2, 2, 3, 3, 73, 11768833, 6578987), 5),
    (94263738724779486179807719843,
     (2, 3, 41, 109, 1283, 6733, 406956308384770777), 2),
)


def certify_large_primes():
    proved = set()
    for q, factors, witness in CERTIFICATES:
        assert prod(factors) == q - 1
        assert all(r in proved or prime(r) for r in set(factors))
        assert pow(witness, q - 1, q) == 1
        assert all(pow(witness, (q - 1) // r, q) != 1
                   for r in set(factors))
        proved.add(q)
    return proved


def exceptional_shapes():
    """Exact closures for the eight branches skipped by both searches."""
    proved = certify_large_primes()
    assert prime(1283)
    assert term(1, 641)[0] == 1283

    # Shapes with one exponent 9 and six exponents 1.  The forced prime
    # 1283 has exponent 1 or 9.  In the former case T_1(1283)=17*151 has
    # forbidden factors below 641.  In the latter case T_9(1283) is prime
    # and forced into an exponent-1 slot, whose local moment has factor 3.
    q9 = 94263738724779486179807719843
    assert q9 in proved and term(9, 1283)[0] == q9
    assert term(1, 1283)[0] == 17 * 151
    assert term(1, q9)[0] % 3 == 0 and 641 % 3

    # Shape (1,33,1,1,1).  If 1283 has exponent 1, its local moment has
    # forbidden factors 17 and 151.  If it has exponent 33, four pairwise-
    # coprime factors require four later primes although only three slots
    # remain.
    assert 545 % 17 and 545 % 151
    blocks33 = (323201, 20441167, 4448844080507, 62725823909107)
    t33 = term(33, 1283)[0]
    assert all(t33 % z == 0 and gcd(z, 545) == 1 for z in blocks33)
    assert all(gcd(x, y) == 1 for x, y in combinations(blocks33, 2))
    assert all(all(z % q for q in range(2, 642) if prime(q))
               for z in blocks33)

    # Shape (28,1,1,1,1).  Five coprime factors, none absorbable by 465
    # and none having a prime divisor at most 641, require five slots; four
    # remain.
    blocks28 = (5101, 9257, 44678639, 228469852277,
                341175491630238271807)
    t28 = term(28, 641)[0]
    assert all(t28 % z == 0 and gcd(z, 465) == 1 for z in blocks28)
    assert all(gcd(x, y) == 1 for x, y in combinations(blocks28, 2))
    assert all(all(z % q for q in range(2, 642) if prime(q))
               for z in blocks28)

    # Shape (37,1,1,1,1).  Both factors of T_37(641) are prime, hence
    # forced.  With the remaining two primes x<y the fixed-point equation
    # is linear in y.  Its monotone quadratic bound leaves 4059 integers.
    q1 = 9380929
    q2 = 289697693504128207776006697304379205714286217970863177269016392293923916988908793873807768199455909
    assert prime(q1) and q2 in proved
    assert term(37, 641)[0] == q1 * q2
    numerator = term(37, 641)[0] * (2 * q1 + 1) * (2 * q2 + 1)
    denominator = term(37, 641)[1] * q1 * q2
    delta = 609 * denominator - 4 * numerator
    lower = 2 * numerator // delta + 1
    disc = 16 * numerator * numerator + 4 * delta * numerator
    upper = (4 * numerator + isqrt(disc)) // (2 * delta)
    assert (lower, upper) == (4060, 8118)
    for x in range(lower, upper + 1):
        if not prime(x):
            continue
        y, remainder = divmod(numerator * (2 * x + 1),
                              delta * x - 2 * numerator)
        assert remainder or y <= x or y in (q1, q2) or not prime(y)

    return 8


HARD_A1 = (154, 482, 1551, 5065, 16656, 20298)


def search_tasks():
    tasks = []
    start = 0
    for hard in HARD_A1:
        while start < hard:
            end = min(hard, start + 100)
            tasks.append((1, 2, start, end))
            start = end
        start = hard + 1
    while start < 22692:
        end = min(22692, start + 100)
        tasks.append((1, 2, start, end))
        start = end
    for a in range(2, 321):
        if a == 28:
            tasks.extend(((28, 29, 0, 3), (28, 29, 4, 66)))
        elif a == 37:
            tasks.extend(((37, 38, 0, 3), (37, 38, 4, 43)))
        else:
            tasks.append((a, a + 1, 0, None))
    return tasks


def integer_worker(task):
    a, b, lo, hi = task
    patterns, nodes, hits = examine(641, a_min=a, a_max=b,
                                    tail_min=lo, tail_max=hi)
    return patterns, nodes, hits


def rational_worker(task):
    a, b, lo, hi = task
    return verify(641, a_min=a, a_max=b, tail_min=lo, tail_max=hi)


def main():
    closed = exceptional_shapes()
    tasks = search_tasks()
    workers = min(24, mp.cpu_count() or 1)
    with mp.Pool(workers) as pool:
        integer = pool.map(integer_worker, tasks)
    with mp.Pool(workers) as pool:
        rational = pool.map(rational_worker, tasks)
    integer_patterns = closed + sum(p for p, _, _ in integer)
    search_nodes = sum(n for _, n, _ in integer)
    integer_hits = [hit for _, _, hits in integer for hit in hits]
    rational_patterns = closed + sum(p for p, _ in rational)
    rational_hits = [hit for _, hits in rational for hit in hits]
    assert integer_patterns == rational_patterns == 44_745
    assert search_nodes == 13_788_029
    assert integer_hits == rational_hits == []
    print(641, integer_patterns, search_nodes, integer_hits,
          rational_patterns, rational_hits)
    print("1,671,995 ordered exponent patterns through least prime 641. "
          "The sole fixed point is 21.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the certificate with assertions enabled.")
    main()

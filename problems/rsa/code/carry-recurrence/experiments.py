"""Seeded mathematical controls and independent arithmetic checks."""
import argparse
import json
import random
from itertools import combinations
from math import isqrt
from pathlib import Path

from flint import fmpz, fmpz_mat, fmpz_poly

from solver import (block_search, carry_candidates, extend_basis, features, radix_digits,
                    recurrence_search, reduce_row, scheduled_radices)
from frontier import floor_sum, line, rectangle


def make_prime(rng, w, degree=None):
    floor = 4 * (1 << w) // 5
    ceiling = 19 * (1 << w) // 20
    if degree is not None:
        h = degree
        t = (2 * w + 2 * h) // (2 * h + 1) + 2
        base = 1 << t
        cap = isqrt((base // 2 - 1) // (h + 1))
        scale = base ** h
        low = (floor + scale - 1) // scale
        high = min(cap, ceiling // scale)
        if low > high:
            raise ArithmeticError("no admissible leading chunk")
    while True:
        if degree is None:
            candidate = rng.randrange(floor, ceiling) | 1
        else:
            coeffs = [rng.randint(-cap, cap) for _ in range(h)]
            if coeffs[0] % 2 == 0:
                continue
            coeffs.append(rng.randint(low, high))
            candidate = int(fmpz_poly(coeffs)(base))
        if candidate >= floor and candidate < ceiling and fmpz(candidate).is_probable_prime():
            return candidate


def carries(p, q):
    n = p * q
    raw = fmpz_poly(radix_digits(p, 2)) * fmpz_poly(radix_digits(q, 2))
    carry = 0
    result = []
    for i in range(n.bit_length()):
        v = int(raw[i]) + carry
        assert v % 2 == ((n >> i) & 1)
        carry = v // 2
        result.append(carry)
    assert carry == 0
    return result


def error_witnesses(n, trace, kind):
    """Produce and independently verify disjoint inconsistent linear subsystems."""
    root = isqrt(n)
    basis = ()
    rows, labels, witnesses = [], [], []
    start = 0
    for i, value in enumerate(trace):
        row = features(kind, i, trace[:i], n, root)
        rows.append(row)
        labels.append(value)
        pivot, reduced, known = reduce_row(basis, row)
        if pivot is not None:
            basis = extend_basis(basis, pivot, reduced, value - known)
        elif value != known:
            aug = [list(x) + [y] for x, y in zip(rows, labels)]
            assert fmpz_mat(rows).rank() < fmpz_mat(aug).rank()
            witnesses.append([start, i])
            start, rows, labels, basis = i + 1, [], [], ()
    return witnesses


def panel(out, large_proofs=False):
    results = []
    for size, repeats in ((384, 4), (512, 4), (2048, 4)):
        for j in range(repeats):
            for kind in ("structured", "ordinary"):
                rng = random.Random(f"carry-recurrence-20261128/{size}/{j}/{kind}")
                h = (2 + j % 4) if kind == "structured" else None
                p = make_prime(rng, size // 2, h)
                q = make_prime(rng, size // 2, h)
                assert p != q
                n = p * q
                assert n.bit_length() == size
                got = block_search(n)
                if got is not None:
                    assert 1 < got[0] < n and n % got[0] == 0 and got[0] in (p, q)
                if kind == "structured":
                    assert got is not None
                trace = carries(p, q)
                cases = {label: error_witnesses(n, trace, label) for label in ("lag1", "public8")}
                proved = False
                if size <= 512 or large_proofs:
                    assert fmpz(p).is_prime() and fmpz(q).is_prime()
                    proved = True
                results.append(dict(size=size, index=j, family=kind, n=str(n), p=str(p), q=str(q),
                                    primality_proved=proved, public_widths=scheduled_radices(n),
                                    hit_width=None if got is None else got[1],
                                    nonzero_carries=sum(c != 0 for c in trace), errors=cases))
                out.write_text(json.dumps(results, indent=1) + "\n")
                print(size, j, kind, "hit", None if got is None else got[1],
                      "certified misses", len(cases["public8"]), flush=True)
    return results


def raw_possible(n, seq=()):
    bits = n.bit_length()
    if len(seq) == bits:
        yield seq
        return
    i = len(seq)
    prev = seq[-1] if seq else 0
    for c in range(bits + 1):
        raw = ((n >> i) & 1) + 2 * c - prev
        if 0 <= raw <= min(i + 1, bits - i) and (i + 1 < bits or c == 0):
            yield from raw_possible(n, seq + (c,))


def admits_rule(n, seq, kind, errors):
    rows = [features(kind, i, seq[:i], n, isqrt(n)) for i in range(len(seq))]
    for skip in combinations(range(len(seq)), min(errors, len(seq))):
        good = [j for j in range(len(seq)) if j not in skip]
        if not good:
            return True
        x = [rows[j] for j in good]
        aug = [list(rows[j]) + [seq[j]] for j in good]
        if fmpz_mat(x).rank() == fmpz_mat(aug).rank():
            return True
    return False


def test_small():
    checks = 0
    for n in range(5, 80, 2):
        feasible = set(raw_possible(n))
        for kind in ("lag1", "lag2", "public8"):
            for budget in (0, 1):
                got = set(carry_candidates(n, kind, budget))
                assert got == {c for c in feasible if admits_rule(n, c, kind, budget)}, (n, kind, budget)
                checks += 1
    rng = random.Random(35818319)
    rectangles = 0
    for k in range(1, 7):
        m = 1 << k
        for _ in range(150):
            n = rng.randrange(m*m) | 1
            u = rng.randrange(m) | 1
            x, X = sorted(rng.choices(range(m+1), k=2))
            y, Y = sorted(rng.choices(range(m+1), k=2))
            v, _, _ = line(n, k, u)
            actual = sum(((u+m*a)*(v+m*b)-n) % (m*m) == 0 for a in range(x, X) for b in range(y, Y))
            assert actual == rectangle(n, k, u, x, X, y, Y)
            rectangles += 1
        if k >= 3:
            for n in range(1, min(m*m, 99), 2):
                assert len({line(n, k, u)[1] for u in range(1, m, 2)}) == m//8
    for _ in range(1600):
        length, m = rng.randrange(45), rng.randrange(1, 70)
        a, b = rng.randrange(-160, 161), rng.randrange(-160, 161)
        assert floor_sum(length, m, a, b) == sum((a*i+b)//m for i in range(length))
    examples = {n: recurrence_search(n, errors=2) for n in (143, 221, 437, 667, 1591, 2501)}
    print(checks, "complete transcript set comparisons;", rectangles, "rectangles; 1600 floor sums")
    print("lag-one budget-two examples (divisor, completed lifts)", examples)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--panel", type=Path)
    parser.add_argument("--prove-large", action="store_true")
    args = parser.parse_args()
    if args.panel:
        panel(args.panel, args.prove_large)
    else:
        test_small()

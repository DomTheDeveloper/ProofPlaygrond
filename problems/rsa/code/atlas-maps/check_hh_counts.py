"""Cross-check HH weighted-sum sieve candidate counts on common predicates.

Two independent agreements are verified, for small inputs and for the public
RSA-100/280/2048 moduli over bounded index windows:

1. Survivor count over a half-open index window computed by the shipped
   discriminant-mask sieve equals a from-scratch enumeration of the defining
   image {a*y+b*x : x*y == N (mod ell)}. These are independent implementations
   of the same local predicate; a matched count is their agreement.

2. Each fresh prime's accepting-residue cardinality equals the Residue Engine's
   proved count (ell + legendre(a*b*N, ell)) / 2 for nondegenerate coefficients.

This is counting only. It does NOT factor RSA-100/280/2048 and implies nothing
about doing so; only residue arithmetic over a finite window is performed. The
large moduli are read from the repository's published solver-strength fixtures.
"""
from __future__ import annotations
import json
from math import gcd
from pathlib import Path

from hh_sieve import DEFAULT_PRIMES, build_index, prepare


def legendre(n: int, ell: int) -> int:
    r = pow(n % ell, (ell - 1) // 2, ell)
    return -1 if r == ell - 1 else r  # 0 if ell | n, else +/-1


def brute_mask(N: int, a: int, b: int, ell: int) -> list[int]:
    """Boolean row of the defining image, by direct enumeration over F_ell."""
    nr = N % ell
    row = [0] * ell
    for x in range(ell):
        for y in range(ell):
            if x * y % ell == nr:
                row[(a * y + b * x) % ell] = 1
    return row


def brute_window_count(N, a, b, m, sigma, i_start, i_stop, primes):
    """Independent survivor count: progression + from-scratch image masks."""
    step = m * m
    tau = 0 if m == 1 else (a * N * pow(sigma, -1, step) + b * sigma) % step
    fresh = [ell for ell in primes if step % ell]
    masks = {ell: brute_mask(N, a, b, ell) for ell in fresh}
    count = 0
    for i in range(i_start, i_stop):
        u = tau + step * i
        if all(masks[ell][u % ell] for ell in fresh):
            count += 1
    return count


def load_public_moduli():
    """Read RSA-100/280/2048 from the published fixtures; skip any that move."""
    path = Path(__file__).resolve().parents[2] / "artifacts/solver-strength/cases-primary.json"
    found = {}
    try:
        data = json.loads(path.read_text())
    except OSError:
        return found

    def walk(node):
        if isinstance(node, dict):
            if node.get("id") in ("RSA-100", "RSA-280", "RSA-2048") and "N" in node:
                found.setdefault(node["id"], int(node["N"]))
            for value in node.values():
                walk(value)
        elif isinstance(node, list):
            for value in node:
                walk(value)

    walk(data)
    return found


def rows_for(N):
    """Valid stationary rows (a*N == b*sigma**2 mod m) with nonzero a,b."""
    specs = [(1, 1, 1, 0)]  # symmetric p+q row, m=1
    for m in (3, 5, 15, 16):
        if gcd(N, m) != 1:
            continue
        for sigma in (1, 2):
            if gcd(sigma, m) != 1:
                continue
            inv = pow(sigma * sigma % m, -1, m)
            for a in (1, 2, -1):
                base = (a % m) * (N % m) % m * inv % m
                for b in (base, base - m, base + m):
                    if b and (a * N - b * sigma * sigma) % m == 0:
                        specs.append((a, b, m, sigma))
                        break
    return specs


def check():
    index = build_index()
    cases = [("small:15", 15), ("small:143", 143), ("small:47897", 47897),
             ("small:1000036000099", 1000036000099)]
    for label, N in sorted(load_public_moduli().items()):
        cases.append((label, N))

    comparisons = []
    cardinality_checks = 0
    windows = ((0, 256), (10, 266), (1000, 1200))
    for label, N in cases:
        for (a, b, m, sigma) in rows_for(N):
            row = prepare(N, a, b, m, sigma, index)
            # (2) per-prime cardinality vs the Residue Engine count formula.
            for ell, mask in row.masks:
                popcount = sum(mask)
                leg = legendre(a * b * N, ell)
                if (a * b * N) % ell:
                    assert popcount == (ell + leg) // 2, (label, a, b, ell, popcount)
                    cardinality_checks += 1
            for (i_start, i_stop) in windows:
                sieve_count = sum(1 for _ in row.candidates(i_start, i_stop))
                brute = brute_window_count(N, a, b, m, sigma, i_start, i_stop, DEFAULT_PRIMES)
                assert sieve_count == brute, (label, a, b, m, sigma, i_start, i_stop,
                                              sieve_count, brute)
                comparisons.append({"input": label, "N_bits": N.bit_length(),
                                    "a": a, "b": b, "m": m, "sigma": sigma,
                                    "window": [i_start, i_stop],
                                    "sieve_count": sieve_count, "enumeration_count": brute,
                                    "match": sieve_count == brute})

    rsa = sorted(c["input"] for c in comparisons if c["input"].startswith("RSA"))
    result = {
        "status": "all counts matched",
        "scope": ("independent survivor-count agreement and Residue Engine cardinality "
                  "formula agreement; counting only, no factorization of any input"),
        "comparisons": len(comparisons),
        "all_matched": all(c["match"] for c in comparisons),
        "cardinality_formula_checks": cardinality_checks,
        "public_moduli_covered": sorted(set(rsa)),
        "detail": comparisons,
    }
    output = Path(__file__).resolve().parents[2] / "artifacts/hh-sieve/count-crosscheck.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    summary = check()
    print(json.dumps({k: summary[k] for k in
                      ("status", "comparisons", "all_matched",
                       "cardinality_formula_checks", "public_moduli_covered")}, indent=2))

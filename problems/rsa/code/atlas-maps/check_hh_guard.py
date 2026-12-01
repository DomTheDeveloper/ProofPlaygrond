"""Independent direct-polynomial check of the block-product order guard.

This deliberately imports none of hh_collision.py.  Polynomial products and
evaluation are elementary loops, so agreement checks algebra and branches
without replaying the optimized implementation's arithmetic routines.
"""

import json
import argparse
import platform
import resource
import sys
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter


def guard(n, a, h):
    b = isqrt(h)
    if b * b < h:
        b += 1
    q, r = divmod(h, b)
    f = [1]
    aj = 1
    for _ in range(b):
        aj = aj * a % n
        nxt = [0] * (len(f) + 1)
        for k, coefficient in enumerate(f):
            nxt[k] = (nxt[k] - coefficient) % n
            nxt[k + 1] = (nxt[k + 1] + aj * coefficient) % n
        f = nxt
    gamma = pow(a, b, n)
    x = 1
    blocks = []
    for s in range(q):
        value = 0
        for coefficient in reversed(f):
            value = (value * x + coefficient) % n
        blocks.append((s * b + 1, b, value))
        x = x * gamma % n
    tail = 1
    ai = pow(a, q * b, n)
    for _ in range(r):
        ai = ai * a % n
        tail = tail * (ai - 1) % n
    if r:
        blocks.append((q * b + 1, r, tail))
    product = 1
    for _, _, value in blocks:
        product = product * value % n
    direct = 1
    for i in range(1, h + 1):
        direct = direct * (pow(a, i, n) - 1) % n
    assert product == direct
    divisor = gcd(product, n)
    if divisor == 1:
        return "certificate", None
    if divisor < n:
        return "factor", divisor
    for start, length, value in blocks:
        if gcd(value, n) == 1:
            continue
        ai = pow(a, start - 1, n)
        for j in range(length):
            ai = ai * a % n
            divisor = gcd(ai - 1, n)
            if 1 < divisor < n:
                return "factor", divisor
            if divisor == n:
                return "order_witness", start + j
        raise AssertionError("nonunit block with only unit factors")
    raise AssertionError("nonunit product with only unit blocks")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    started = perf_counter()
    outcomes = {"certificate": 0, "factor": 0, "order_witness": 0}
    examples = {}
    for n in range(3, 81):
        prime_divisors = [
            p for p in range(2, n + 1)
            if n % p == 0 and all(p % d for d in range(2, isqrt(p) + 1))
        ]
        for a in range(1, n):
            if gcd(a, n) != 1:
                continue
            for h in range(1, min(20, n) + 1):
                kind, value = guard(n, a, h)
                outcomes[kind] += 1
                examples.setdefault(kind, {"N": n, "alpha": a, "H": h,
                                           "returned_value": value})
                if kind == "certificate":
                    assert all(pow(a, i, p) != 1
                               for p in prime_divisors
                               for i in range(1, h + 1))
                elif kind == "factor":
                    assert 1 < value < n and n % value == 0
                else:
                    assert 1 <= value <= h and pow(a, value, n) == 1
    result = {
        "status": "passed",
        "cases": sum(outcomes.values()),
        "N_range_inclusive": [3, 80],
        "H_range": "1 <= H <= min(20,N)",
        "alpha_range": "all units modulo each N",
        "outcomes": outcomes,
        "first_examples": examples,
        "checks": ["block product equals direct product",
                   "certificate checked at every prime divisor",
                   "proper factor verified by division",
                   "small-order witness verified by exponentiation"],
        "limitation": "finite correctness check; no runtime exponent inferred",
    }
    elapsed = perf_counter() - started
    cpu = next((line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                if line.startswith('model name')), 'unreported')
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    result.update(elapsed_seconds=elapsed,
                  hardware={'python':sys.version.split()[0], 'platform':platform.platform(), 'cpu':cpu},
                  cost_record={'model':'independent finite exhaustive verifier; all setup and oracle work included in measured query time',
                               'T_build':{'seconds':0,'scope':'no reusable index'},
                               'T_setup':{'seconds':None,'included_in':'T_online'},
                               'T_online':{'seconds':elapsed,'parameters':{'cases':sum(outcomes.values()),'max_N':80,'max_H':20}},
                               'T_verify':{'seconds':None,'included_in':'T_online'},
                               'S_index':{'bytes':0},
                               'S_peak':{'process_peak_RSS_KiB':peak}})
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result))


if __name__ == "__main__":
    main()

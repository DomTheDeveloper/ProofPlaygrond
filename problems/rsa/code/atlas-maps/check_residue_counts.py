#!/usr/bin/env python3
"""Independent exhaustive checks of exact residue-image cardinalities.

This verifies finite instances of the formulas; the proofs do not depend on
these checks. It is not a factoring speed benchmark. No complete CRT list is
built, and no performance claim about RSA-size inputs is made.
"""
from __future__ import annotations
import gc
import json
import os
from pathlib import Path
import platform
import resource
import sys
from time import perf_counter


def primes_to(limit: int) -> list[int]:
    return [p for p in range(3, limit + 1, 2)
            if all(p % d for d in range(2, int(p**0.5) + 1))]


def chi(n: int, p: int) -> int:
    return 1 if pow(n % p, (p - 1) // 2, p) == 1 else -1


def square_count(p: int, e: int) -> int:
    """Distinct square residues modulo p^e; artificial R[-1]=R[0]=1."""
    if e <= 0:
        return 1
    return (p - 1) * p ** (e - 1) // 2 + square_count(p, e - 2)


def image(n: int, m: int) -> set[int]:
    return {(x + n * pow(x, -1, m)) % m
            for x in range(1, m) if __import__('math').gcd(x, m) == 1}


def main() -> None:
    started = perf_counter()
    counts = {'prime_image_cases': 0, 'prime_power_image_cases': 0,
              'two_power_bound_cases': 0, 'weighted_prime_image_cases': 0}
    phase_times: dict[str, float] = {}
    max_m = 0
    max_entries = 0
    max_set_shallow_bytes = 0

    def track(s: set[int], m: int) -> None:
        nonlocal max_m, max_entries, max_set_shallow_bytes
        max_m = max(max_m, m)
        max_entries = max(max_entries, len(s))
        max_set_shallow_bytes = max(max_set_shallow_bytes, sys.getsizeof(s))

    phase = perf_counter()
    for p in primes_to(97):
        for n in range(1, p):
            s = image(n, p)
            c = chi(n, p)
            assert len(s) == (p + c) // 2, (p, n, s)
            squared = {v * v % p for v in s}
            expected = (p + 1 + c * (1 + (-1 if p % 4 == 3 else 1))) // 4
            assert len(squared) == expected, (p, n, squared)
            assert (len(squared) == 1) == (p == 3 or (p == 5 and c == -1))
            counts['prime_image_cases'] += 1
            track(s, p)
    phase_times['prime_image_seconds'] = perf_counter() - phase

    phase = perf_counter()
    for p in [3, 5, 7, 11]:
        for e in range(1, 6):
            m = p ** e
            if m > 20000:
                continue
            for n in range(1, min(m, 100)):
                if n % p == 0:
                    continue
                s = image(n, m)
                expected = (p - 1) * p ** (e - 1) // 2 if chi(n, p) == -1 else (
                    (p - 3) * p ** (e - 1) // 2 + 2 * square_count(p, e - 2))
                assert len(s) == expected, (p, e, n, len(s), expected)
                assert 12 * len(s) >= m
                counts['prime_power_image_cases'] += 1
                track(s, m)
    phase_times['prime_power_image_seconds'] = perf_counter() - phase

    phase = perf_counter()
    for e in range(1, 13):
        m = 2 ** e
        for n in range(1, min(m, 100), 2):
            s = image(n, m)
            assert 128 * len(s) >= m, (e, n, len(s))
            counts['two_power_bound_cases'] += 1
            track(s, m)
    phase_times['two_power_bound_seconds'] = perf_counter() - phase

    phase = perf_counter()
    for p in primes_to(19):
        inverses = [(x, pow(x, -1, p)) for x in range(1, p)]
        for n in range(1, p):
            for a in range(1, p):
                for b in range(1, p):
                    s = {(b * x + a * n * inv) % p for x, inv in inverses}
                    assert len(s) == (p + chi(a * b * n, p)) // 2
                    counts['weighted_prime_image_cases'] += 1
                    track(s, p)
    phase_times['weighted_prime_image_seconds'] = perf_counter() - phase

    cpu = 'unavailable'
    try:
        for line in Path('/proc/cpuinfo').read_text().splitlines():
            if line.startswith('model name'):
                cpu = line.split(':', 1)[1].strip()
                break
    except OSError:
        pass
    elapsed = perf_counter() - started
    result = {
        'scope': 'Finite exhaustive formula verification, not a factoring benchmark',
        'status': 'all assertions passed',
        'counts': counts,
        'total_cases': sum(counts.values()),
        'elapsed_seconds': elapsed,
        'phase_seconds': phase_times,
        'hardware': {'cpu': cpu, 'platform': platform.platform(),
                     'python': platform.python_version(), 'single_python_process': True},
        'storage': {'persistent_residue_index_bytes': 0,
                    'largest_modulus_enumerated': max_m,
                    'largest_residue_set_entries': max_entries,
                    'largest_residue_set_shallow_bytes': max_set_shallow_bytes,
                    'process_peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss},
        'cost_record': {
            'T_build': '0 persistent-index build; small sets built inside verification',
            'T_setup': 'included in elapsed_seconds',
            'T_online': 'not applicable: this is verification, not an index query',
            'T_verify': 'elapsed_seconds (all phases)',
            'S_index': '0 persistent bytes',
            'S_peak': 'process_peak_rss_kib includes interpreter and sets'},
        'example': {'modulus': 7, 'N_mod_modulus': 1,
                    'allowed_sum_residues': sorted(image(1, 7)),
                    'allowed_squared_sum_residues': sorted({v*v % 7 for v in image(1, 7)})},
    }
    output = Path(__file__).resolve().parents[2] / "artifacts/hh-sieve/residue-counts.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()

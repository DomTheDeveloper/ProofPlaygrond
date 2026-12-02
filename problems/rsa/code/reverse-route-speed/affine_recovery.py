#!/usr/bin/env python3
"""Complete N-only affine row recovery for fixed synthetic inputs below 2^32.

Public byline: Dom the Developer.
This bounded research control has no target-input command line.  Its
completeness claim is for distinct odd primes of the same bit length.
It uses no table, cache, generated factor, or previous input's state.
"""
from math import isqrt


def _validate(N):
    if type(N) is not int or not 15 <= N < (1 << 32) or not N & 1:
        raise ValueError('Require an odd synthetic integer 15 <= N < 2^32')


def solve(N, stats=None):
    """Return (larger factor, smaller factor), or None in the stated domain.

    The timed path has no work counters.  Passing a dictionary selects
    the separately audited instrumented path, useful outside timings.
    """
    if stats is not None:
        return _solve_counted(N, stats)
    _validate(N)
    n = (N.bit_length() + 1) // 2
    m = (n + 1) // 2
    M = 1 << m
    mask = M - 1
    lo, hi = 1 << (n - 1), (1 << n) - 1
    qh = isqrt(N)
    ql = max(lo, (N + hi - 1) // hi)
    pl = max(lo, (N + qh - 1) // qh)
    vh = hi >> m
    for a in range(1, M, 2):
        start = ql + ((a - ql) & mask)
        if start > qh:
            continue
        inverse = pow(a, -1, M)
        b = (N * inverse) & mask
        c = (N - a * b) >> m
        A = (inverse * c) & mask
        B = (-inverse * b) & mask
        vl = (pl - b + mask) >> m
        v = (A + B * (start >> m)) & mask
        for q in range(start, qh + 1, M):
            if vl <= v <= vh:
                p = b + (v << m)
                if p * q == N:
                    return p, q
            v = (v + B) & mask
    return None


def _solve_counted(N, stats):
    _validate(N)
    n = (N.bit_length() + 1) // 2
    m = (n + 1) // 2
    M = 1 << m
    mask = M - 1
    lo, hi = 1 << (n - 1), (1 << n) - 1
    qh = isqrt(N)
    ql = max(lo, (N + hi - 1) // hi)
    pl = max(lo, (N + qh - 1) // qh)
    vh = hi >> m
    stats.update(factor_bits=n, block_modulus=M, prefix_capacity=M // 2,
                 prefixes_considered=0, prefixes_built=0,
                 modular_inverse_calls=0, candidate_rows=0,
                 exact_product_checks=0, false_modular_candidates=0,
                 rectangle_count_queries=0, witness_queries=0,
                 smaller_factor_low=ql, smaller_factor_high=qh,
                 larger_factor_low=pl, larger_factor_high=hi)
    for a in range(1, M, 2):
        stats['prefixes_considered'] += 1
        start = ql + ((a - ql) & mask)
        if start > qh:
            continue
        stats['prefixes_built'] += 1
        stats['modular_inverse_calls'] += 1
        inverse = pow(a, -1, M)
        b = (N * inverse) & mask
        c = (N - a * b) >> m
        A = (inverse * c) & mask
        B = (-inverse * b) & mask
        vl = (pl - b + mask) >> m
        v = (A + B * (start >> m)) & mask
        for q in range(start, qh + 1, M):
            stats['candidate_rows'] += 1
            if vl <= v <= vh:
                p = b + (v << m)
                stats['exact_product_checks'] += 1
                if p * q == N:
                    return p, q
                stats['false_modular_candidates'] += 1
            v = (v + B) & mask
    return None


def trial_plain(N, stats=None):
    """Plain ascending odd trial division in the same equal-width domain."""
    _validate(N)
    n = (N.bit_length() + 1) // 2
    checks = 0
    for q in range((1 << (n - 1)) | 1, isqrt(N) + 1, 2):
        if stats is not None:
            checks += 1
        if N % q == 0:
            if stats is not None:
                stats['quotient_checks'] = checks
            return N // q, q
    if stats is not None:
        stats['quotient_checks'] = checks
    return None


def trial_refined(N, stats=None):
    """Control isolating the sound q >= ceil(N / (2^n-1)) pruning rule."""
    _validate(N)
    n = (N.bit_length() + 1) // 2
    lo, hi = 1 << (n - 1), (1 << n) - 1
    start = max(lo, (N + hi - 1) // hi) | 1
    checks = 0
    for q in range(start, isqrt(N) + 1, 2):
        if stats is not None:
            checks += 1
        if N % q == 0:
            if stats is not None:
                stats['quotient_checks'] = checks
            return N // q, q
    if stats is not None:
        stats['quotient_checks'] = checks
    return None

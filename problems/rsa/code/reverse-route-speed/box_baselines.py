#!/usr/bin/env python3
"""Controls isolating algorithm changes from removal of work counters.

Public byline: Dom the Developer.
The original published source is retained byte-for-byte in original/.
The mathematical box traversal below matches that source.  Its validation
cap is raised from 2^20 to 2^32 solely for fixed synthetic audit inputs.
"""
from math import isqrt
from original.affine_count import rectangle_count
from original.affine_minimum import first_rectangle_witness


def ceildiv(x, y):
    return -((-x) // y)


def solve(N, stats=None):
    if stats is not None:
        answer, work = solve_instrumented(N)
        stats.update(work)
        return answer
    if not 15 <= N < (1 << 32) or N % 2 == 0:
        raise ValueError('Fixed synthetic odd-input control below 2^32')
    n = (N.bit_length() + 1) // 2
    M = 1 << ((n + 1) // 2)
    lo, hi = 1 << (n - 1), (1 << n) - 1
    qh = min(isqrt(N), hi)
    for a in range(1, M, 2):
        inverse = pow(a, -1, M)
        b = N * inverse % M
        c = (N - a * b) // M
        A = inverse * c % M
        B = -inverse * b % M
        ul = max(0, ceildiv(lo - a, M))
        ur = min(M, (qh - a) // M + 1)
        vl = max(0, ceildiv(max(lo, ceildiv(N, qh)) - b, M))
        vr = min(M, (hi - b) // M + 1)
        stack = [(ul, ur, vl, vr)]
        while stack:
            l, r, s, t = stack.pop()
            if l >= r or s >= t:
                continue
            low = (a + M * l) * (b + M * s)
            high = (a + M * (r - 1)) * (b + M * (t - 1))
            if not low <= N <= high:
                continue
            count = rectangle_count(M, A, B, l, r, s, t)
            if count == 0:
                continue
            if count == 1:
                uv = first_rectangle_witness(M, A, B, l, r, s, t)
                assert uv is not None
                u, v = uv
                q, p = a + M * u, b + M * v
                if p * q == N:
                    return p, q
                continue
            if r - l >= t - s:
                h = (l + r) // 2
                stack.extend([(h, r, s, t), (l, h, s, t)])
            else:
                h = (s + t) // 2
                stack.extend([(l, r, h, t), (l, r, s, h)])
    return None


def solve_instrumented(N):
    # Original body retained except for the bound and validation message.
    if not 15 <= N < (1 << 32) or N % 2 == 0:
        raise ValueError('Fixed synthetic odd-input control below 2^32')
    n = (N.bit_length() + 1) // 2; M = 1 << ((n + 1) // 2)
    lo = 1 << (n - 1); hi = (1 << n) - 1; qh = min(isqrt(N), hi)
    work = dict(prefix_capacity=M // 2, prefixes_built=0, boxes=0,
                count_queries=0, witness_queries=0,
                exact_product_checks=0, false_modular_candidates=0)
    for a in range(1, M, 2):
        work['prefixes_built'] += 1
        inverse = pow(a, -1, M); b = N * inverse % M; c = (N - a * b) // M
        A = inverse * c % M; B = -inverse * b % M
        ul = max(0, ceildiv(lo - a, M)); ur = min(M, (qh - a) // M + 1)
        vl = max(0, ceildiv(max(lo, ceildiv(N, qh)) - b, M)); vr = min(M, (hi - b) // M + 1)
        stack = [(ul, ur, vl, vr)]
        while stack:
            l, r, s, t = stack.pop(); work['boxes'] += 1
            if l >= r or s >= t: continue
            low = (a + M * l) * (b + M * s); high = (a + M * (r - 1)) * (b + M * (t - 1))
            if not low <= N <= high: continue
            work['count_queries'] += 1
            count = rectangle_count(M, A, B, l, r, s, t)
            if count == 0: continue
            if count == 1:
                work['witness_queries'] += 1
                uv = first_rectangle_witness(M, A, B, l, r, s, t)
                assert uv is not None
                u, v = uv; q = a + M * u; p = b + M * v
                work['exact_product_checks'] += 1
                if p * q == N: return (p, q), work
                work['false_modular_candidates'] += 1
                continue
            if r - l >= t - s:
                h = (l + r) // 2; stack.extend([(h, r, s, t), (l, h, s, t)])
            else:
                h = (s + t) // 2; stack.extend([(l, r, h, t), (l, r, s, h)])
    return None, work

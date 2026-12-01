"""Exact finite-window batched collision attachment for stationary HH rows.

This module supplies the collision stage for caller-provided rows and a common
index window.  It does not choose a covering family of short lattice vectors or
claim a new factoring exponent.  Polynomial arithmetic is exact over Z/NZ,
including composite N: division is only by monic polynomials.
"""
from bisect import bisect_left
from itertools import groupby
from math import gcd, isqrt, prod
from time import perf_counter


def _trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a or [0]


def _mul(a, b, modulus):
    """Polynomial multiplication via carry-free integer Kronecker packing."""
    if a == [0] or b == [0]:
        return [0]
    bound = min(len(a), len(b)) * (modulus - 1) ** 2
    width = max(1, (bound.bit_length() + 7) // 8)
    aa = int.from_bytes(b''.join(x.to_bytes(width, 'little') for x in a), 'little')
    bb = int.from_bytes(b''.join(x.to_bytes(width, 'little') for x in b), 'little')
    size = len(a) + len(b) - 1
    packed = (aa * bb).to_bytes(size * width, 'little')
    return _trim([int.from_bytes(packed[i * width:(i + 1) * width], 'little')
                  % modulus for i in range(size)])


def _inverse_series(f, size, modulus):
    """Inverse modulo X**size; used only with constant coefficient one."""
    if not f or f[0] != 1 or size < 1:
        raise ValueError('series inverse requires constant coefficient one')
    g = [1]
    while len(g) < size:
        target = min(2 * len(g), size)
        fg = _mul(f[:target], g, modulus)[:target]
        correction = [(-x) % modulus for x in fg]
        correction[0] = (2 - fg[0]) % modulus
        g = _mul(g, correction, modulus)[:target]
        g += [0] * (target - len(g))
    return g


def _remainder(a, divisor, modulus):
    """Fast monic division, valid without a field or unknown inverses."""
    a = _trim(list(a))
    if divisor[-1] != 1:
        raise ValueError('polynomial divisor must be monic')
    degree = len(divisor) - 1
    if degree == 0:
        return [0]
    if len(a) <= degree:
        return a
    count = len(a) - degree
    inv = _inverse_series(divisor[::-1], count, modulus)
    qrev = _mul(a[::-1][:count], inv, modulus)[:count]
    qrev += [0] * (count - len(qrev))
    product = _mul(qrev[::-1], divisor, modulus)
    return _trim([(a[i] - (product[i] if i < len(product) else 0)) % modulus
                  for i in range(degree)])


def _product_tree(points, modulus):
    if not points:
        return []
    levels = [[[-x % modulus, 1] for x in points]]
    while len(levels[-1]) > 1:
        old = levels[-1]
        levels.append([_mul(old[i], old[i + 1], modulus)
                       if i + 1 < len(old) else old[i]
                       for i in range(0, len(old), 2)])
    return levels


def _evaluate(poly, points, modulus):
    """Product/remainder-tree multipoint evaluation; repeated points allowed."""
    tree = _product_tree(points, modulus)
    if not tree:
        return []
    remainders = [_remainder(poly, tree[-1][0], modulus)]
    for level in reversed(tree[:-1]):
        remainders = [_remainder(remainders[i // 2], node, modulus)
                      for i, node in enumerate(level)]
    return [r[0] for r in remainders]


def order_guard(N, alpha, H):
    """Certify ord_p(alpha)>H for every prime p|N, or return a factor/period.

    P=prod_{i=1}^H(alpha**i-1) is computed in rectangular blocks by polynomial
    multipoint evaluation.  gcd(P,N)=1 is the certificate.  A gcd equal to N
    is refined into a block and then at most ceil(sqrt(H)) individual terms.
    If ord_N(alpha)>H is promised, the small_order outcome cannot occur.
    """
    if not all(isinstance(x, int) for x in (N, alpha, H)):
        raise TypeError('N, alpha, H must be integers')
    if N < 2 or H < 0:
        raise ValueError('require N>=2 and H>=0')
    alpha %= N
    ga = gcd(alpha, N)
    if ga != 1:
        return {'status': 'factor' if ga < N else 'nonunit', 'factor': ga,
                'H': H, 'verified': 1 < ga < N and N % ga == 0}
    if H == 0:
        return {'status': 'certified', 'H': 0, 'product_mod_N': 1,
                'gcd': 1, 'block_size': 0, 'full_blocks': 0, 'tail_terms': 0}
    B = isqrt(H - 1) + 1
    blocks, tail = divmod(H, B)
    inverse = pow(alpha, -1, N)
    roots, v = [], 1
    for _ in range(B):
        v = v * inverse % N
        roots.append(v)
    polynomial = _product_tree(roots, N)[-1][0]
    coefficient = pow(alpha, B * (B + 1) // 2, N)
    stride = pow(alpha, B, N)
    points, v = [], 1
    for _ in range(blocks):
        points.append(v)
        v = v * stride % N
    values = [(coefficient * x) % N for x in _evaluate(polynomial, points, N)]
    tail_values = []
    v = pow(alpha, blocks * B, N)
    for _ in range(tail):
        v = v * alpha % N
        tail_values.append((v - 1) % N)
    product = 1
    for x in values + tail_values:
        product = product * x % N
    g = gcd(product, N)
    record = {'H': H, 'product_mod_N': product, 'gcd': g,
              'block_size': B, 'full_blocks': blocks, 'tail_terms': tail}
    if g == 1:
        return dict(record, status='certified')
    if g < N:
        return dict(record, status='factor', factor=g, verified=N % g == 0)
    for block, value in enumerate(values):
        g = gcd(value, N)
        if g == 1:
            continue
        if g < N:
            return dict(record, status='factor', factor=g, verified=N % g == 0)
        v = pow(alpha, block * B, N)
        for j in range(1, B + 1):
            v = v * alpha % N
            g = gcd(v - 1, N)
            if 1 < g < N:
                return dict(record, status='factor', factor=g, verified=N % g == 0,
                            refined_terms=j)
            if g == N:
                return dict(record, status='small_order', period=block * B + j,
                            refined_terms=j)
    for j, value in enumerate(tail_values, start=blocks * B + 1):
        g = gcd(value, N)
        if 1 < g < N:
            return dict(record, status='factor', factor=g, verified=N % g == 0)
        if g == N:
            return dict(record, status='small_order', period=j)
    raise AssertionError('nonunit product must contain a nonunit term')


def _crt(residues):
    x, M = 0, 1
    for ell, residue in residues:
        x += M * (((residue - x) * pow(M, -1, ell)) % ell)
        M *= ell
    return x, M


def _centered_row(row, align):
    phase, L = _crt([(ell, row.tau * pow(row.step, -1, ell) % ell)
                     for ell, _ in row.masks])
    if not align:
        phase = 0
    masks = tuple((ell, bytes(mask[(row.tau + row.step * (k - phase)) % ell]
                             for k in range(ell)))
                  for ell, mask in row.masks)
    return phase, L, masks


def _interval_union(intervals):
    merged = []
    for lo, hi in sorted(intervals):
        if merged and lo <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(hi, merged[-1][1]))
        else:
            merged.append((lo, hi))
    return merged


def _candidate_plan(rows, i_start, i_stop, align):
    records = []
    for idx, row in enumerate(rows):
        phase, L, masks = _centered_row(row, align)
        records.append((masks, idx, row, phase))
    records.sort(key=lambda entry: entry[0])
    plans = []
    H = 0
    proxy = 0
    for masks, group in groupby(records, key=lambda entry: entry[0]):
        members = [(idx, row, phase) for _, idx, row, phase in group]
        intervals = _interval_union((i_start + p, i_stop + p) for _, _, p in members)
        W = sum(hi - lo for lo, hi in intervals)
        period = prod(ell for ell, _ in masks)
        survivors = prod(sum(mask) for _, mask in masks)
        upper = sum(((hi - lo) // period) * survivors
                    + min((hi - lo) % period, survivors) for lo, hi in intervals)
        H = max(H, intervals[-1][1] - intervals[0][0] - 1)
        proxy += min(W, survivors) + upper
        plans.append((masks, members, intervals, period, survivors, W))
    proxy += isqrt(H) + 1
    return plans, H, proxy


def _accepted_indices(masks, intervals, period, survivors, W):
    """Enumerate only hits when a CRT list is cheap; otherwise scan the union.

    No complete CRT expansion larger than the direct scan is constructed.
    No gaps between shifted input windows are scanned. In the CRT branch,
    sorted residues permit O(log(S)+output) work per interval after compilation.
    """
    if survivors == 0:
        return
    if survivors > W:
        for lo, hi in intervals:
            for k in range(lo, hi):
                if all(mask[k % ell] for ell, mask in masks):
                    yield k
        return
    residues, M = [0], 1
    for ell, mask in masks:
        inv = pow(M, -1, ell)
        allowed = [r for r, value in enumerate(mask) if value]
        residues = [old + M * (((r - old) * inv) % ell)
                    for old in residues for r in allowed]
        M *= ell
    residues.sort()
    for lo, hi in intervals:
        quotient, remainder = divmod(lo, period)
        base = quotient * period
        left = bisect_left(residues, remainder)
        while base < hi:
            right = bisect_left(residues, hi - base)
            for at in range(left, right):
                yield base + residues[at]
            base += period
            left = 0


def collide(rows, beta, i_start, i_stop, *, align='auto', partition=None,
            row_windows=None):
    """Find a proper split from supplied stationary rows by batched collisions.

    All rows must share N, m, and configured residue-prime index. Each row
    represents u=tau+m²*i on the requested half-open window.  A true witness in
    any supplied row/window is retained.  A small_order result asks for a new
    beta; exhausted means only that these supplied rows were exhausted.
    The implementation uses generic exact polynomial multipoint evaluation,
    not the specialized geometric evaluation routine in the published HH analysis.
    align=True/False forces a strategy; 'auto' chooses the smaller declared
    enumeration-plus-order-span work proxy. That proxy is not a runtime claim.
    partition='hierarchy' or 'unfiltered' instead uses the original common
    interval.  The hierarchy certifies at most its J baby entries in total;
    its mask compilation and planning are additional charged setup work.
    Optional row_windows refine that interval and require a partition mode.
    """
    rows = tuple(rows)
    if not rows:
        raise ValueError('at least one row is required')
    if not isinstance(beta, int) or not isinstance(i_start, int) or not isinstance(i_stop, int):
        raise TypeError('beta and interval endpoints must be integers')
    if i_stop < i_start:
        raise ValueError('invalid half-open interval')
    if align not in (True, False, 'auto'):
        raise ValueError("align must be True, False, or 'auto'")
    if partition not in (None, 'hierarchy', 'unfiltered'):
        raise ValueError('invalid collision partition mode')
    if row_windows is not None and partition is None:
        raise ValueError('row_windows requires a partition mode')
    N, step, primes = rows[0].N, rows[0].step, tuple(rows[0].index.flags)
    if any(r.N != N or r.step != step or tuple(r.index.flags) != primes for r in rows):
        raise ValueError('collision rows require common N, step and residue-prime index')
    times = {'setup': 0.0, 'guard': 0.0, 'collision': 0.0, 'verify': 0.0}
    metrics = {'rows': len(rows), 'window_length': i_stop - i_start,
               'i_start': i_start, 'i_stop': i_stop,
               'aligned': None, 'requested_alignment': align,
               'groups': 0, 'baby_entries': 0,
               'giants_processed': 0, 'global_matches': 0, 'polynomial_degrees': 0}
    if i_start == i_stop:
        return {'status': 'exhausted', 'factor_pair': None, 'metrics': metrics, 'seconds': times}
    start = perf_counter()
    beta %= N
    g = gcd(beta, N)
    if g != 1:
        times['setup'] = perf_counter() - start
        return {'status': 'factor' if g < N else 'nonunit',
                'factor_pair': tuple(sorted((g, N // g))) if g < N else None,
                'metrics': metrics, 'seconds': times}
    alpha = pow(beta, step, N)
    if partition is not None:
        from hh_partition import partition_plan
        plans, H, proxy, certificate = partition_plan(rows, i_start, i_stop,
                                                    mode=partition, windows=row_windows)
        align = False
        metrics['partition_certificate'] = certificate
    elif align == 'auto':
        raw = _candidate_plan(rows, i_start, i_stop, False)
        shifted = _candidate_plan(rows, i_start, i_stop, True)
        align = shifted[2] < raw[2]
        plans, H, proxy = shifted if align else raw
        metrics['planning_proxies'] = {'raw': raw[2], 'aligned': shifted[2]}
    else:
        plans, H, proxy = _candidate_plan(rows, i_start, i_stop, align)
    metrics.update(groups=len(plans), exponent_span=H + 1, aligned=align,
                   index_modulus=plans[0][3], guard_H=H,
                   enumeration_work_proxy=proxy,
                   planned_union_positions=sum(plan[5] for plan in plans),
                   planned_CRT_residues=sum(p[4] for p in plans if p[4] <= p[5]),
                   planned_direct_positions=sum(p[5] for p in plans if p[4] > p[5]))
    times['setup'] = perf_counter() - start
    start = perf_counter()
    guard = order_guard(N, alpha, H)
    times['guard'] = perf_counter() - start
    if guard['status'] != 'certified':
        factor = guard.get('factor')
        pair = tuple(sorted((factor, N // factor))) if guard['status'] == 'factor' else None
        return {'status': guard['status'], 'factor_pair': pair, 'guard': guard,
                'metrics': metrics, 'seconds': times}
    start = perf_counter()
    for masks, members, intervals, period, survivors, W in plans:
        babies = [(k, pow(alpha, k, N))
                  for k in _accepted_indices(masks, intervals, period, survivors, W)]
        metrics['baby_entries'] += len(babies)
        ordered = sorted((value, k) for k, value in babies)
        lookup_values = [value for value, _ in ordered]
        if any(x == y for x, y in zip(lookup_values, lookup_values[1:])):
            raise AssertionError('certified order must make baby values distinct')
        giants = []
        for idx, row, phase in members:
            giant = pow(beta, row.a * N + row.b - row.tau, N) * pow(alpha, phase, N) % N
            metrics['giants_processed'] += 1
            position = bisect_left(lookup_values, giant)
            if position < len(ordered) and ordered[position][0] == giant:
                metrics['global_matches'] += 1
                i = ordered[position][1] - phase
                check_start = perf_counter()
                pair = row.recover(row.tau + step * i) if i_start <= i < i_stop else None
                times['verify'] += perf_counter() - check_start
                if pair:
                    times['collision'] = perf_counter() - start - times['verify']
                    return {'status': 'factor', 'factor_pair': pair, 'via': 'global_match',
                            'row': idx, 'index': i, 'guard': guard,
                            'metrics': metrics, 'seconds': times}
            else:
                giants.append(giant)
        if not giants or not babies:
            continue
        polynomial = _product_tree(giants, N)[-1][0]
        metrics['polynomial_degrees'] += len(giants)
        values = _evaluate(polynomial, [value for _, value in babies], N)
        for (k, baby), value in zip(babies, values):
            g = gcd(value, N)
            if g == N:
                for giant in giants:
                    g = gcd(baby - giant, N)
                    if 1 < g < N:
                        break
                else:
                    raise AssertionError('global equality was removed before collision search')
            if 1 < g < N:
                check_start = perf_counter()
                pair = tuple(sorted((g, N // g)))
                if pair[0] * pair[1] != N:
                    raise AssertionError('invalid gcd factor')
                times['verify'] += perf_counter() - check_start
                times['collision'] = perf_counter() - start - times['verify']
                return {'status': 'factor', 'factor_pair': pair, 'via': 'batch_gcd',
                        'guard': guard, 'metrics': metrics, 'seconds': times}
    times['collision'] = perf_counter() - start - times['verify']
    return {'status': 'exhausted', 'factor_pair': None, 'guard': guard,
            'metrics': metrics, 'seconds': times}


def cost_record(rows, result, *, distinct_inputs=1, build_seconds=None,
                peak_bytes=None):
    """Six-part ledger; separates abstract fast-arithmetic and Python costs.

    Integer multiplication cost is left as M_int, not silently treated as a
    unit operation or asserted to be quasi-linear for this Python interpreter.
    Classical schoolbook bounds remain valid for the reference implementation.
    Source-row preparation is external and must be added to setup by callers.
    """
    rows = tuple(rows)
    if distinct_inputs < 1:
        raise ValueError('Q_distinct_inputs must be positive')
    metrics = result['metrics']
    operands = [metrics.get('guard_H', 0), metrics.get('index_modulus', 1),
                metrics.get('partition_certificate', {}).get('period', 1),
                metrics['i_start'], metrics['i_stop'],
                metrics['i_start'] + metrics.get('index_modulus', 1),
                metrics['i_stop'] + metrics.get('index_modulus', 1)]
    for row in rows:
        operands.extend((row.N, row.a, row.b, row.m, row.sigma, row.tau,
                         row.step, row.a * row.N + row.b - row.tau,
                         4 * row.a * row.b * row.N, *row.index.flags))
        for i in (metrics['i_start'], max(metrics['i_start'], metrics['i_stop'] - 1)):
            u = row.tau + row.step * i
            operands.extend((u, u * u - 4 * row.a * row.b * row.N))
    bits = max(1, *(abs(x).bit_length() for x in operands))
    times = result['seconds']
    setup = times['setup'] + times['guard']
    all_measured = build_seconds is not None
    return {
        'model': 'exact classical integer arithmetic; M_int(s) is the cost of s-bit integer multiplication',
        'parameters': {**metrics, 'known_operand_bits': bits,
                       'Q_distinct_inputs': distinct_inputs},
        'notation': {
            'R': 'input rows', 'D': 'total selected baby entries if all groups are processed',
            'E': 'local-mask and chosen CRT/direct candidate-enumeration work, including per-interval searches',
            'H': 'largest exponent-span difference inside a collision group',
            'E_mask': 'bits occupied by the prepared local mask arrays',
            'P(d,b)': 'O(M_int(d*(2*b+log(2*d))) + d*(b+log(2*d))^2) for packed modular polynomial multiplication',
            'b': 'bit bound including N, coefficients, exponents, CRT data and all proposed u and discriminants',
        },
        'T_build': {'bound': 'shared square flags and optional CRT indices are external; add their recorded build cost',
                    'seconds': build_seconds},
        'T_setup': {'bound': 'row preparation external; O(R*(1+sum ell)*(b^2+log(2*R)) + R*F*b^3 + R*log(2*R)*b^2) for direct mask normalization, CRT phases, optional union hierarchy, interval merging and deterministic sorting, plus O(P(ceil(sqrt(H)),b)*log(2+H)^2 + sqrt(H)*b^3) for the guard; schoolbook-safe',
                    'seconds': setup, 'guard_seconds': times['guard']},
        'T_online': {'bound': 'E plus sum_groups O(P(R_g+D_g,b)*log(2+R_g+D_g)^2 + (R_g+D_g)*b^3); schoolbook-safe including exponentiation and gcds',
                     'seconds': times['collision']},
        'T_verify': {'bound': 'O(V*b^2*log(2*b)) for V attempted integer weighted recoveries; gcd splits checked exactly',
                     'seconds': times['verify']},
        'S_index': {'bound': 'external shared square flags O(sum ell) bytes; no factor-answer table'},
        'S_peak': {'bound': 'O(E_mask + (R+D+sqrt(H))*b*log(2+R+D+H)) bits for exact product/remainder trees and lists, conservatively',
                   'python_traced_peak_bytes': peak_bytes},
        'abstract_fast_arithmetic': 'For polynomially bounded parameters and O(log N)-bit row data, fast integer/polynomial subroutines give soft O(R+D+sqrt(H)+E_enum) bit work, hiding powers of log N; beta/order generation and covering-row construction remain external.',
        'amortization': {'formula': 'T_build/Q + sum_input(T_setup+T_online+T_verify)/Q',
                         'seconds_per_distinct_input': ((build_seconds + sum(times.values())) / distinct_inputs
                                                        if all_measured else None)},
        'scope': 'Finite supplied-row collision attachment. No covering-row theorem, unknown-RSA benchmark or improved factoring exponent is claimed.',
    }

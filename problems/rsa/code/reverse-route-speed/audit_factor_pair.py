#!/usr/bin/env python3
"""Independent fixed-domain wheel/recovery audit. By Dom the Developer.

No performance measurements, tuning, external targets, or large held-out runs.
"""
from pathlib import Path
import argparse
import ast
import hashlib
import importlib.util
import json
from math import isqrt
import sys

HERE = Path(__file__).resolve().parent
FROZEN_SHA = 'a09a9b5ce87b731234e557193c96fa7770a1c5e0bd0a4e5772c2c233de8d33be'
K = 128


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load_kernel(path):
    assert sha(path.read_bytes()) == FROZEN_SHA, 'The reviewed kernel has changed'
    spec = importlib.util.spec_from_file_location('independent_review_factor_pair', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def verify_wheel(kernel):
    squares = {y * y % K for y in range(K)}
    expected = bytearray()
    offset_checks = gap_checks = rejected_intermediate_checks = 0
    cycle_points = 0
    densities = []
    assert kernel.WHEEL_MODULUS == K
    assert len(kernel._TABLES) == K // 2
    for row, residue in enumerate(range(1, K, 2)):
        allowed = [((x * x - residue) % K) in squares for x in range(K)]
        assert any(allowed)
        offsets, gaps = kernel._TABLES[row]
        assert len(offsets) == len(gaps) == K
        expected_offsets = []
        expected_gaps = []
        for x in range(K):
            offset = next(d for d in range(K) if allowed[(x + d) % K])
            gap = next(d for d in range(1, K + 1) if allowed[(x + d) % K])
            expected_offsets.append(offset)
            expected_gaps.append(gap)
            assert offsets[x] == offset, ('offset', residue, x)
            assert gaps[x] == gap, ('gap', residue, x)
            assert allowed[(x + offsets[x]) % K]
            assert allowed[(x + gaps[x]) % K]
            for d in range(offsets[x]):
                assert not allowed[(x + d) % K]
                rejected_intermediate_checks += 1
            for d in range(1, gaps[x]):
                assert not allowed[(x + d) % K]
                rejected_intermediate_checks += 1
            offset_checks += 1
            gap_checks += 1
        expected.extend(expected_offsets)
        expected.extend(expected_gaps)
        first = next(x for x in range(K) if allowed[x])
        actual_cycle = []
        x = first
        while x < first + K:
            actual_cycle.append(x)
            x += gaps[x % K]
        assert x == first + K
        assert actual_cycle == [x for x in range(first, first + K) if allowed[x % K]]
        cycle_points += len(actual_cycle)
        densities.append(sum(allowed))
    actual = b''.join(offsets + gaps for offsets, gaps in kernel._TABLES)
    assert actual == bytes(expected)
    return squares, dict(
        odd_target_residues=64, starting_residues_per_target=128,
        square_residue_count=len(squares), offset_checks=offset_checks,
        positive_gap_checks=gap_checks,
        rejected_intermediate_residue_checks=rejected_intermediate_checks,
        complete_period_cycles=64, cycle_points_checked=cycle_points,
        allowed_residue_counts=densities, exact_bytes=len(actual),
        table_sha256=sha(actual), independently_regenerated_sha256=sha(bytes(expected)),
        all_entries_minimal=True, complete_period_coverage=True)


def reference_pairs(N):
    """Divisibility/bit-length reference, without wheel or midpoint formulas."""
    return [(N // q, q) for q in range(isqrt(N), 1, -1)
            if N % q == 0 and (N // q).bit_length() == q.bit_length()]


def independent_bounds(N):
    """Check the floor stop through its equivalent integer inequality."""
    n = (N.bit_length() + 1) // 2
    low, high = 1 << (n - 1), (1 << n) - 1
    root = isqrt(N)
    feasible_q = [q for q in range(1, root + 1, 2)
                  if low <= q <= high and N <= q * high]
    if not feasible_q:
        return low, high, root + 1, root
    qlow = min(feasible_q)
    start = root if root * root == N else root + 1
    stop = max(x for x in range(high + 1) if qlow * (2 * x - qlow) <= N)
    return low, high, start, stop


def trace_lines(source):
    tree = ast.parse(source)
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'getPair')
    square_line = next(n.lineno for n in ast.walk(fn)
                       if isinstance(n, ast.Assign)
                       and isinstance(n.value, ast.Call)
                       and isinstance(n.value.func, ast.Name) and n.value.func.id == 'isqrt')
    guard_line = next(n.lineno for n in ast.walk(fn)
                      if isinstance(n, ast.If) and isinstance(n.test, ast.BoolOp)
                      and any(isinstance(v, ast.BinOp) and isinstance(v.op, ast.Mult)
                              for v in ast.walk(n.test)))
    return square_line, guard_line


def actual_trace(kernel, N, square_line, guard_line):
    visited = []
    exact_checks = []
    rejected_square_hits = []
    code = kernel.getPair.__code__

    def trace(frame, event, arg):
        if frame.f_code is not code:
            return None
        if event == 'line':
            state = frame.f_locals
            if frame.f_lineno == square_line:
                x, delta = state['x'], state['delta']
                assert delta == x * x - N and delta >= 0
                visited.append((x, delta))
            elif frame.f_lineno == guard_line:
                p, q = state['p'], state['q']
                assert p * q == N
                if state['low'] <= q <= p <= state['high']:
                    exact_checks.append((p, q))
                else:
                    rejected_square_hits.append((p, q))
        return trace

    prior = sys.gettrace()
    try:
        sys.settrace(trace)
        answer = kernel.getPair(N)
    finally:
        sys.settrace(prior)
    return answer, visited, exact_checks, rejected_square_hits


def verify_recovery(kernel, source, squares):
    square_line, guard_line = trace_lines(source)
    cases = recovered = absent = square_inputs = multiple_pairs = 0
    square_tests = exact_product_checks = rejected_square_hits = 0
    empty_windows = skipped_midpoints = 0
    input_digest = hashlib.sha256()
    trace_digest = hashlib.sha256()
    for N in range(15, 1 << 14, 2):
        pairs = reference_pairs(N)
        reference = pairs[0] if pairs else None
        bounds = independent_bounds(N)
        assert kernel._bounds(N) == bounds, ('bounds', N)
        answer, trace, checks, rejected = actual_trace(kernel, N, square_line, guard_line)
        assert answer == reference, ('recovery', N, answer, reference)
        stats = {}
        assert kernel.getPair(N, stats) == answer
        low, high, start, stop = bounds
        terminal = None if answer is None else sum(answer) // 2
        end = stop if terminal is None else terminal
        expected_midpoints = [x for x in range(start, end + 1)
                              if (x * x - N) % K in squares]
        assert [x for x, _ in trace] == expected_midpoints, ('trace', N)
        assert stats['square_tests'] == len(trace), ('test diagnostics', N)
        assert stats['exact_product_checks'] == len(checks), ('product diagnostics', N)
        assert stats['midpoint_start'] == start and stats['midpoint_stop'] == stop
        assert stats['terminal_midpoint'] == terminal
        assert stats['factor_low'] == low and stats['factor_high'] == high
        skipped = max(0, end - start + 1) - len(trace)
        assert stats['skipped_midpoints'] == skipped
        assert stats['wheel_modulus'] == K
        for p, q in pairs:
            midpoint = (p + q) // 2
            assert start <= midpoint <= stop
            assert (midpoint * midpoint - N) % K in squares
        if answer is not None:
            p, q = answer
            assert 2 <= q <= p and p * q == N
            assert p.bit_length() == q.bit_length()
            recovered += 1
        else:
            absent += 1
        if isqrt(N) ** 2 == N:
            assert answer == (isqrt(N), isqrt(N))
            square_inputs += 1
        multiple_pairs += len(pairs) > 1
        empty_windows += start > stop
        square_tests += len(trace)
        exact_product_checks += len(checks)
        rejected_square_hits += len(rejected)
        skipped_midpoints += skipped
        cases += 1
        input_digest.update(f'{N}\n'.encode())
        trace_digest.update(json.dumps([N, answer, trace, checks, stats], sort_keys=True).encode() + b'\n')
    assert cases == 8185
    return dict(domain='Every odd integer 15 <= N < 2^14', cases=cases,
                recovered_in_equal_width_window=recovered, returned_none=absent,
                square_inputs=square_inputs, multiple_balanced_pair_inputs=multiple_pairs,
                empty_midpoint_windows=empty_windows, actual_traced_square_tests=square_tests,
                actual_traced_product_checks=exact_product_checks,
                rejected_square_hits=rejected_square_hits,
                skipped_midpoints=skipped_midpoints,
                all_answers_match_independent_divisor_reference=True,
                all_diagnostic_counts_match_actual_traces=True,
                all_visited_midpoints_match_direct_residue_enumeration=True,
                all_balanced_factor_midpoints_inside_bounds=True,
                input_sha256=input_digest.hexdigest(), trace_sha256=trace_digest.hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', type=Path, default=HERE / 'factor_pair.py')
    parser.add_argument('--output', type=Path, default=HERE.parents[1] / 'artifacts/reverse-route-speed/fermat/factor-pair-independent-audit.json')
    args = parser.parse_args()
    kernel_path = args.kernel.resolve()
    source = kernel_path.read_text()
    kernel = load_kernel(kernel_path)
    squares, wheel = verify_wheel(kernel)
    recovery = verify_recovery(kernel, source, squares)
    invalid = [-15, 0, 1, 3, 13, 14, 16, True, False, 15.0, '15', None, (1 << 32) + 1]
    for N in invalid:
        for stats in [None, {}]:
            try:
                kernel.getPair(N, stats)
            except ValueError:
                pass
            else:
                raise AssertionError(('invalid input accepted', N))
    assert sha(kernel_path.read_bytes()) == FROZEN_SHA
    result = dict(public_byline='Dom the Developer', all_verified=True,
                  kernel_source_sha256=FROZEN_SHA,
                  audit_source_sha256=sha(Path(__file__).read_bytes()),
                  wheel=wheel, recovery=recovery,
                  invalid_input_rejections=len(invalid) * 2,
                  source_unchanged=True,
                  scope=['Independent exact correctness and diagnostic audit; no timing measurements.',
                         'All actual recovery runs are the fixed complete domain below 2^14.',
                         'The out-of-range 2^32+1 case tests immediate validation rejection only.',
                         'No external targets, larger held-out runs, or tuning.',
                         'The reference permits composite factors and squares; primality is not inferred.'])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(dict(all_verified=True, table_sha256=wheel['table_sha256'],
                          recovery=recovery), indent=2))


if __name__ == '__main__':
    main()

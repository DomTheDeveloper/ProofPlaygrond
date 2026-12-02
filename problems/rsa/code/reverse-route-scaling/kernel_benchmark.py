#!/usr/bin/env python3
"""Reproducible supplied-operand modular arithmetic through 8192-bit precision.

Author: Dom the Developer
Inputs are an odd target and an independently supplied odd operand. This
program evaluates their modular partner; it does not select integer factors.
"""
from pathlib import Path
import argparse
import hashlib
import json
import platform
import random
import statistics
import time
import tracemalloc

RSA = Path(__file__).resolve().parents[2]
DEFAULT_OUT = RSA / 'artifacts/reverse-route-scaling/arithmetic/kernel_benchmark.json'


def inverse_doubling(operand, bits, trace=None):
    if bits < 1 or operand % 2 != 1:
        raise ValueError('Positive precision and an odd supplied operand are required')
    value, precision = 1, 1
    while precision < bits:
        precision = min(2 * precision, bits)
        mask = (1 << precision) - 1
        reduced_operand = operand & mask
        value = (value * (2 - reduced_operand * value)) & mask
        if trace is not None:
            trace.append((precision, value))
    return value


def evaluate_partner(target, operand, bits):
    return (target * inverse_doubling(operand, bits)) & ((1 << bits) - 1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, default=DEFAULT_OUT)
    parser.add_argument('--samples', type=int, default=64)
    args = parser.parse_args()
    if not 1 <= args.samples <= 256:
        parser.error('This bounded audit accepts 1 to 256 samples per precision')
    rng = random.Random(20261202)
    rows = []
    overall = time.perf_counter()
    for bits in [2**k for k in range(1, 14)]:
        start = time.perf_counter()
        cases = [(rng.getrandbits(bits) | (1 << (bits-1)) | 1,
                  rng.getrandbits(bits) | (1 << (bits-1)) | 1)
                 for _ in range(args.samples)]
        setup_seconds = time.perf_counter() - start
        digest = hashlib.sha256()
        for target, operand in cases:
            width = (bits + 7) // 8
            digest.update(target.to_bytes(width, 'big'))
            digest.update(operand.to_bytes(width, 'big'))
        start = time.perf_counter()
        checked_updates = 0
        for target, operand in cases:
            trace = []
            inv = inverse_doubling(operand, bits, trace)
            assert inv == pow(operand, -1, 1 << bits)
            assert len(trace) == bits.bit_length() - 1
            for precision, value in trace:
                assert (operand * value) % (1 << precision) == 1
            partner = evaluate_partner(target, operand, bits)
            assert (operand * partner) % (1 << bits) == target
            assert evaluate_partner(target, partner, bits) == operand
            checked_updates += len(trace)
        verify_seconds = time.perf_counter() - start
        timings = []
        repeats = 8
        for target, operand in cases:
            start_ns = time.perf_counter_ns()
            for _ in range(repeats):
                evaluate_partner(target, operand, bits)
            timings.append((time.perf_counter_ns() - start_ns) / repeats)
        tracemalloc.start()
        for target, operand in cases:
            evaluate_partner(target, operand, bits)
        _, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        rows.append(dict(precision_bits=bits,log2_precision=bits.bit_length()-1,
            samples=len(cases),input_sha256=digest.hexdigest(),all_verified=True,
            updates_per_evaluation=bits.bit_length()-1,
            checked_update_invariants=checked_updates,
            online_median_ns=statistics.median(timings),
            online_min_ns=min(timings),online_max_ns=max(timings),
            setup_input_generation_seconds=setup_seconds,
            reference_and_invariant_verification_seconds=verify_seconds,
            peak_traced_evaluation_bytes=peak,precomputed_factor_records=0))
    report = dict(public_byline='Dom the Developer',
        experiment='Supplied-operand modular partner evaluation',
        model='Odd target and odd operand are both inputs; modulus is 2^precision_bits.',
        seed=20261202,python=platform.python_version(),machine=platform.machine(),
        implementation='Two multiplications per Newton update, with operand truncation at each doubling.',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        total_cases=sum(r['samples'] for r in rows),all_verified=True,
        total_elapsed_seconds=time.perf_counter()-overall,rows=rows,
        interpretation=[
            'Timings measure Python arithmetic on supplied operands, not factor recovery from N alone.',
            'Precision doubling counts are exact; empirical timing ratios are not asymptotic proofs.',
            'Python temporary workspace is measured separately; this is not an ancilla-free circuit implementation.',
            'Input generation and independent verification costs are recorded outside the online timing.',
            'The arbitrary-width algebraic correctness theorem is in NewtonPartner.lean.'])
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'output':str(args.output),'total_cases':report['total_cases'],
        'all_verified':True,'rows':[{'bits':r['precision_bits'],
        'updates':r['updates_per_evaluation'],'median_us':r['online_median_ns']/1000,
        'peak_bytes':r['peak_traced_evaluation_bytes']} for r in rows]},indent=2))


if __name__ == '__main__':
    main()

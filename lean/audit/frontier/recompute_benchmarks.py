#!/usr/bin/env python3
"""Recompute descriptive statistics from archived timings; run no solvers.

By Dom the Developer. Usage: python recompute_benchmarks.py RAW.jsonl.gz OUT.json
"""
import gzip
import hashlib
import json
from pathlib import Path
from statistics import median
import sys

source, output = map(Path, sys.argv[1:])
with gzip.open(source, 'rt') as stream:
    rows = [json.loads(line) for line in stream]
observations = 0
for row in rows:
    for method, durations in row['durations_ns'].items():
        assert durations and all(x > 0 for x in durations)
        assert median(durations) == row['median_ns'][method]
        observations += len(durations)
cohort = [r for r in rows if r['product_bits'] == 32]
pairs = [('boxes_no_counters', 'affine_rows'), ('boxes_original', 'affine_rows'),
         ('trial_refined', 'affine_rows'),
         ('fermat_parity', 'fermat_wheel128'), ('trial_refined', 'fermat_wheel128')]
comparisons = []
for baseline, candidate in pairs:
    base = [median(r['durations_ns'][baseline]) for r in cohort]
    new = [median(r['durations_ns'][candidate]) for r in cohort]
    ratios = [b / n for b, n in zip(base, new)]
    comparisons.append(dict(baseline=baseline, candidate=candidate,
        baseline_median_ns=median(base), candidate_median_ns=median(new),
        ratio_of_medians=median(base)/median(new), paired_median_ratio=median(ratios),
        minimum_paired_ratio=min(ratios), maximum_paired_ratio=max(ratios),
        candidate_wins=sum(n < b for b, n in zip(base, new))))
result = dict(status='recomputed_archived_data_not_new_timings',
    source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
    cases=len(rows), duration_observations=observations, medians_match=True,
    cohort_product_bits=32, cohort_cases=len(cohort), comparisons=comparisons)
output.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))

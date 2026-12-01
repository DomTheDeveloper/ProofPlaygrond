# Frozen benchmark sources

`sum_extraction_7ff70c1.py` is the exact previous solver used as the baseline in
`optimization-benchmark.json`. It is a frozen benchmark fixture, not the current
solver. Its original local commit was `7ff70c1`; reproducing the benchmark does
not require that commit because the exact source is included here.

Expected SHA-256:
`08fa0bda05e851bddb29beccb7ccec24ec2257506828901d6410ec24a7f6c392`.
The current `../check_optimization.py` verifies this hash before loading it.

`check_optimization_at_measurement.py` preserves the exact driver bytes used for
the recorded run, matching the artifact's `benchmark_sha256`. Its old git-based
baseline lookup has been replaced with the bundled, verified file in the current
driver. Use the current driver for reproduction; the archived driver is an audit
record. This packaging change did not change the measured solver source or rerun
the timing experiment.

The exact `solve_factor.py` used for the 196-window challenge measurement is
retained as `solve_factor_at_challenge_measurement.py`. The current module only
expands two complexity-description strings to charge survivor bit extraction and
temporary prefix workspace; its search operations are unchanged by that edit.
The original measurement hash remains in `solver-challenge-windows.json`.

`geniustree_at_challenge_measurement.py` preserves the measured dispatch source.
The current dispatch only replaces a stale historical index-size description
with a reference to the actual measured result fields. Search operations are
unchanged by this descriptive correction.

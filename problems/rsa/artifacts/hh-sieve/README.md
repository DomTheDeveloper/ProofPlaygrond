# Stationary weighted-sum sieve: proofs and exact checks

[Paper](../../papers/sieve-barriers/paper.pdf) · [LaTeX](../../papers/sieve-barriers/paper.tex) · [Residue proofs](../../papers/sieve-barriers/residue-proofs.tex) · [Implementation](../../code/atlas-maps/hh_sieve.py)

The completed result has two distinct scopes. Complete residue lists modulo M have M^(1-o(1)) entries, even when M contains prime powers. In a stationary weighted-sum row, square flags at primes already dividing m are redundant. Fresh primes can filter that row, but its mask depends on its coefficients and offset.

Neither statement proves that general factoring is hard. The implementation is a local filter and exact witness verifier; full Harvey–Hittmeir lattice construction, global coverage and batch collision search are separate.

## Reproduce

From the repository root:

```bash
python problems/rsa/code/atlas-maps/check_hh_sieve.py
python problems/rsa/code/atlas-maps/check_residue_counts.py
python problems/rsa/code/atlas-maps/geniustree.py 47897 --minus3-blocks 0 --two-square-steps 0 --sieve-index-limit 0 --hh-window 1 8 15 2 0 20
```

The first two commands write their reports here. All mathematical checks use Python's standard library. The optional budget-plot renderer additionally uses NumPy and Matplotlib. Build the paper from its directory with `tectonic -X compile paper.tex` or a complete LaTeX installation; the two input TeX files and budget figure belong beside it.

## What the reports establish

| File | Contents |
| --- | --- |
| [verification.json](verification.json) | Exact local-mask oracle, signed-recovery oracle, stationary-row checks, a row-dependent-mask counterexample, explicit public example, and full replay inputs with the six-part cost record. |
| [residue-counts.json](residue-counts.json) | Prime, odd prime-power, power-of-two and weighted-image checks; timing and storage. |
| [integration.json](integration.json) | Unchanged inherited API outputs on eight inputs, pinned baseline commit and hashes, and CLI/API agreement for the new option. |

The weighted local oracle checks 82,142 masks, including 9,598 degenerate cases. The stationary check visits 7,020 rows and 35,100 candidate values, with 62,400 individual skipped-prime checks. The signed recovery oracle compares 57,744 values against independent divisor enumeration. The separate residue-count verifier checks 15,334 cases.

## Replay interpretation

Eleven distinct products of Lucas–Lehmer-checked Mersenne primes span 20–3,482 input bits. **Their known factors choose the rows and windows.** The 2,827 indices produce 28 local survivors and 11 verified splits. This checks false-negative behavior and exact large-integer arithmetic. It is not a benchmark for discovering unknown factors.

Each measured component is in `verification.json`: shared flag construction, per-input setup, window scanning, and exact recovery. One measured pass used CPython 3.12.14 on an exposed Intel Xeon Platinum 8573C, one Python process, with `tracemalloc` enabled. The reusable flag payload is 158 bytes; reachable Python index objects occupy 1,510 bytes by `getsizeof`; the traced cohort peak is 22,896 bytes. The traced figure includes retained report data and excludes interpreter, native allocations and process RSS. These storage measures have different scopes.

The separate residue-count check took 2.373 seconds and reported 10,600 KiB peak process RSS. It built no persistent index. Its largest enumerated modulus was 16,807 and its largest temporary image had 7,203 entries.

For Q distinct inputs, the shared setup is charged as `T_build/Q + mean(T_setup + T_online + T_verify)`. Per-input parameters and all four timing totals are retained rather than extrapolated to RSA challenge work factors. The public `solve` wrapper builds its local index when the optional window is requested; callers making repeated kernel queries can explicitly reuse `build_index()`.

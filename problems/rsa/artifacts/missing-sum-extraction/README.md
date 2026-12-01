# The Missing Sum: complete replay and extraction results

**Subsequent completed work:** [Integrated factor solver, new recoveries and larger challenge attempts](solver-progress.md). This page preserves the original replay and its measured implementation; current solver changes and measurements are documented in that follow-up.

November 30, 2026 (Pacific time). Base repository snapshot: `22842c08f2e4788e6ec4dcc6efab2e05b4982928`.

**All six uploaded programs ran successfully. The new streaming implementation recovered all 332 synthetic trials (331 distinct products), and no factor was found in the bounded public-challenge searches.** This is a completed reproducibility and implementation study. Complete written proofs accompany the local arithmetic results; no Lean compilation or general factoring breakthrough is claimed.

[Code and API](../../code/missing-sum-extraction/) · [Complete proofs](proofs.md) · [Original replay](original-replay/run_manifest.json) · [Benchmark data](improvements/benchmark-summary.json) · [Challenge windows](challenge-windows-expanded.json) · [Direct CRT counts](direct-counts.json)

## 1. The six original programs

The source files are retained byte for byte in [original](../../code/missing-sum-extraction/original/). Their SHA-256 hashes match the attached archive. Each program ran as its own process, with stdout, stderr, exit status, elapsed time, CPU time and Linux maximum RSS preserved. Every process exited zero and stderr was empty.

| Program | Wall seconds | Peak process RSS, KiB | Observed result |
| --- | ---: | ---: | --- |
| `verify.py` | 0.703 | 45,212 | All five checks true; 10403 = 101 × 103 |
| `extract.py` | 1.107 | 75,456 | 11/11 returned the correct pair |
| `wall.py` | 0.554 | 54,536 | Finite count calculation and fitted line reproduced |
| `cov.py` | 10.951 | 125,948 | 210/210 true sums retained |
| `mitm2.py` | 0.505 | 44,600 | 3/3 returned the correct pair |
| `ceil2.py` | 0.051 | 16,252 | Printed estimates reproduced; no GNFS benchmark |

The six-process total was 13.871 seconds, including interpreter/dependency startup. `verify.py` has no fixed random seed; a separately labelled seed-zero replay also passed. Its randomized original output cannot retrospectively identify every sampled pair, which is why that limitation is explicit. The seeded programs have exact reconstructed input manifests.

The upload's bit labels are generation budgets. Coverage labelled 36/44/50 bits actually used 34–35/42–43/48–49 bits, and the three MITM inputs have 27/34/43 bits. Fresh comparison cohorts enforce exact product bit lengths.

The largest balanced upload input is 47 bits: its full sum interval has 1,194,833 integers, its filters leave one survivor, and its final square check returns the correct pair. Plain Fermat makes 113,676 exact checks on that same input. The sieve must still pay for processing its full arrays before its one final check.

## 2. A streaming extractor using the RSA directory

The implementation reuses the existing sparse prime-square, dyadic and progression machinery in `atlas-maps`. It adds a contiguous warmup block followed by bounded progression slabs, verifies survivors immediately, and retains no full-interval array or full survivor list. Python integers carry the large absolute coordinates; the bit masks contain only bounded local offsets.

The solver receives N, public endpoints, public budgets and a reusable index. Prime labels enter only test generation and post-return verification. Its results distinguish `factor`, `exhausted`, `unknown` and unsupported even inputs. A verified factor is a proper split with the requested sum and an exact product check; for arbitrary composite inputs it need not be a pair of primes. A miss excludes only a completely processed interval. A partially processed slab does not become an exclusion certificate.

The principal cohort consists of 11 original extraction cases, 210 original coverage cases, three original MITM cases, and 108 newly generated cases at exact 24, 32, 40, 48, 56 and 64 bits. The overlap `N=14509823791` occurs once in each of the uploaded coverage and MITM corpora, so 332 successful trials represent 331 distinct products.

### Concrete performance comparison

Three fresh sequential worker processes measured each method. On the same 47-bit balanced upload input:

| Method | Median query/accounting time |
| --- | ---: |
| Uploaded full-array sieve | 157.415945 ms |
| Uploaded Fermat baseline | 33.615344 ms |
| Streaming query with an already built index | 0.113791 ms |
| Streaming constructor plus query, from measured medians | 18.779702 ms |

The warm comparison is about 1,383× on this input. It combines streaming, early stopping and the repository's stronger prime-square filters; it is not an asymptotic speedup claim. The constructor-inclusive accounting is about 8.38× and is a sum of measured medians, not a separately timed cold invocation. The constructor includes its automatically executed serialization and object-size diagnostics. Python import time is outside these per-query comparisons.

The default index occupies 589,608 bytes serialized, and 743,399 bytes in the measured Python object graph. Its median build was 15.527016 ms; constructor including diagnostics was 18.665911 ms. Full per-input setup, online and exact-verification records are retained.

Fermat wins on the close-prime examples: its first square check succeeds, whereas packed setup takes tens of microseconds. The sorted CRT interval join also loses on the three small uploaded cases. These outcomes are part of the report; the comparison is not restricted to favorable inputs.

### Higher local powers under the same budget

The optional index uses square flags modulo 2^10 and 3^5, constructing the N-specific rows during charged setup. It considers the old layout alongside the stronger candidates and chooses by planned blocks, then projected positions.

| Actual product bits | Trials | Default | Higher 2-adic prefix | Higher 2- and 3-adic prefixes |
| --- | ---: | ---: | ---: | ---: |
| 64 | 24 | 24 | 24 | 24 |
| 72 | 24 | 21 | 22 | 22 |
| 80 | 24 | 5 | 5 | 5 |

Every method has the same 4,096-block budget and 100,000 exact-square budget. These 72 fresh balanced inputs are separate from the principal comparison cohort. The stronger row produces one additional complete 72-bit recovery. A single shared-host timing pass does not establish a general runtime advantage. [All inputs, layouts, counters and timings](improvements/lift-ablation.json).

## 3. The cost claims that needed correction

1. **The original sieve is not segmented.** `np.arange(L,U+1)` allocates the entire interval. Work and memory depend on its width W, even if one final square check remains.
2. **A CRT count is not a CRT factorization run.** `wall.py` computes cardinalities; it never builds the huge full lists. The unused MITM definition inside `extract.py` is not executed by that script.
3. **Half-table memory is not MITM runtime.** The uploaded method scans arithmetic progressions. The new cyclic sorted join pays `O(B log B + A log B + K)` comparison/output operations for an interval shorter than its combined modulus, plus list construction, multiword arithmetic and exact verification. A and B are partial-list sizes; K is the output count. Multiple periods incur additional lifts.
4. **The fitted 0.410 is not a permanent exponent.** For consecutive odd primes through y, `log2|R_M| = log2(M) - k + O(log log y)`. At the first M exceeding a balanced interval, `log2|R_M| = b/2 - (1+o(1))*b/(2 log2 b)`. The leading coefficient tends to one half.
5. **An average is not this interval's survivor count.** `W*|R_M|/M` is the exact mean over uniformly translated intervals modulo M. The actual interval determined by N needs its own count.
6. **GNFS was not run.** The displayed 2^117 at 2048 bits substitutes into a leading heuristic asymptotic formula; it is not a measured runtime, number of operations, or calibrated security estimate.

These statements concern the specified constructions. They establish no lower bound for unrestricted factoring algorithms.

## 4. Direct counts on the actual challenge integers

The repository archive supplies all 54 challenge integers and 26 recorded known pairs. This study takes the 28 entries whose archived row contains no factors. That is an archival selection rule, not a claim that their worldwide status was freshly established.

There is no need to extrapolate from small inputs to count the residue classes. We multiply exact local cardinalities as integers without constructing the sets. The table displays logarithms of those exact counts:

| Target | Input bits | log2 balanced interval width | log2 classes: uploaded odd-prime rule | log2 classes: best tested prime-power layout |
| --- | ---: | ---: | ---: | ---: |
| RSA-280 | 928 | 460.786 | 397.050 | 386.592 |
| RSA-2048 | 2048 | 1020.777 | 894.549 | 886.393 |

For comparison, the upload's fitted line prints about 2^836 classes for 2048 bits. Direct calculation on RSA-2048 gives about 2^894.55 for the uploaded stopping rule; its square-root half-list proxy is about 2^447.27 entries, with no square-root runtime conclusion.

The improved layout searches exactly 720 choices: powers of two with exponent 2 through 16, powers of 3 with exponent 1 through 6, powers of 5 with exponent 1 through 4, powers of 7 with exponent 1 through 2, followed by the shortest consecutive odd-prime prefix making M exceed W. It uses only N and public parameters. It minimizes full-period class count within that finite grid; it is not a globally optimal modulus theorem. It improves constants dramatically in some cases, while the remaining counts are still enormous. Blindly replacing every prime by its square actually gives worse full-period counts at this stopping criterion; local selectivity and global modulus size must be optimized together.

All 28 targets have all four model counts in [direct-counts.json](direct-counts.json). The record retains exact M, exact |R_M|, its factorization and exact rational translated-interval means. The balanced interval is a hypothetical search geometry; we do not assume the challenges satisfy its ratio promise.

## 5. Bounded public-challenge extraction

For each archived target, select eight windows with starts evenly spaced across
`ceil(sqrt(N)) .. floor(sqrt(9*N/8))`. Each expanded window contains 2^32 consecutive half-sum positions. The coordinates, selection rule, budgets and arithmetic screens use only N. A 65,536-block cap and 100,000-square cap apply per window. The script stops the whole experiment on the first verified factor.

Observed expanded pass:

- 28 targets and 224 disjoint-per-target windows.
- All 224 windows fully exhausted; none hit a work cap.
- 962,072,674,304 half-sum positions excluded through necessary modular conditions and exact checks.
- 998,768 packed blocks processed, representing 4,036,701,414 progression positions after the prefix.
- 424 exact candidate-square tests; **zero factors**.
- 8.381834 s driver time, in addition to index construction and diagnostics.

The excluded position count is logical coverage achieved by packed modular masks, not a claim of that many scalar square tests. These scattered windows occupy a tiny fraction of the full possible interval. The first window at each target is a regression against much larger initial exclusions already recorded in the repository. This run does not supersede those earlier prefix bounds.

### Six measured costs for the expanded pass

| Field | Observed value and scope |
| --- | --- |
| T_build | 17.213402 ms shared index build; automatically executed diagnostics add 3.144386 ms |
| T_setup | 0.153873 s summed N-specific setup over 224 windows |
| T_online | 8.207756 s summed packed traversal and filtering |
| T_verify | 0.003853 s summed exact candidate checks |
| S_index | 590,895 serialized bytes; 745,068 bytes in the measured object graph |
| S_peak | 14,224 KiB process maximum RSS, including interpreter and retained output records |

Arithmetic is arbitrary precision, with bounded-width packed masks. Source and input hashes are recorded. Timings come from a shared virtualized Intel Xeon Platinum 8573C host with 9 visible CPUs, Python 3.12.14, NumPy 2.3.5 and SymPy 1.14.0; the streaming challenge script itself uses the standard library. These are observed runs, not hardware-independent forecasts.

## 6. Mathematical results and independent review

[proofs.md](proofs.md) gives complete arguments for the Carmichael/totient identity, exact sum decoding, odd-prime and odd-prime-power fiber cardinalities, the exact two-adic criterion and all-exponent cardinalities, CRT mean counts, the asymptotic correction, and scaling covariance `R_m(c^2*N)=c*R_m(N)`.

The covariance identifies two signed-sum templates at an odd prime power and four at a power of two, with per-query square-root/scaling work explicitly charged. It is a possible compression of a full quadratic-size row table; shared square flags already use linear-size storage. No automatic runtime improvement is claimed for that theoretical representation.

The new local results connect directly to Hittmeir's hyperbolic sieve. [Hittmeir v2](https://arxiv.org/html/2205.10074v2), Theorem 3.5, gives the corrected prime-power recurrence; the two-adic counts agree with his computational observations and are proved here. This is checked mathematics and implementation of known theory, with no claim to a new general factoring algorithm or publication priority.

Independent direct unit-fiber checks passed 1,162 odd-prime-power cases, 1,023 two-power counts, 1,022 two-adic predicates and 74,433 scaling identities. Separate reviews cover budget semantics, exact coverage, nonunit products, wraparound, negative/huge interval endpoints and constructed large-integer arithmetic. Those constructed large products use known narrow intervals for correctness and are not unknown-factor RSA benchmarks. [Reviews](reviews/review-notes.md) · [Mathematical checks](math-checks.json) · [Core checks](improvements/checks.json) · [API and CLI checks](integration-checks.json).

One independently found even-input coverage defect was fixed before the final core was measured. A separate reasoning review proves that completing all progression lanes in a slab justifies its excluded prefix, and that optional higher-power rows preserve every genuine pair.

### Compatibility with the subsequent Residue Engine update

The branch also includes the newer upstream residue-lifts publication at
`0898d73`. Its complete interval reporters and adaptive removal of redundant
prime-power lifts are consistent with this study. Ten additional interval
comparisons matched the common candidate counts between its `SplitCRT` and this
study's CRT join, including public RSA-280/RSA-2048 windows and two exact recovery
examples. This is a compatibility check, not a new timing comparison. The tested
streaming dependencies are unchanged by that upstream update.
[Compatibility record](residue-engine-checks.json) ·
[Existing Residue Engine](../../code/residue-lifts/).

## 7. Reproduce and use

From the repository root, use a fresh output directory for measured runs:

```sh
missing_sum_out=$(mktemp -d)
python problems/rsa/code/missing-sum-extraction/replay_originals.py --output "$missing_sum_out/replay"
python problems/rsa/code/missing-sum-extraction/benchmark_extraction.py --original-dir problems/rsa/code/missing-sum-extraction/original --corpus "$missing_sum_out/replay/seeded_corpora.json" --output "$missing_sum_out/improvements"
python problems/rsa/code/missing-sum-extraction/direct_counts.py --output "$missing_sum_out"
python problems/rsa/code/missing-sum-extraction/challenge_audit.py --window-bits 32 --max-blocks 65536 --dyadic-bits 10 --triadic-power 5 --label challenge-windows-expanded --output "$missing_sum_out"
python problems/rsa/code/missing-sum-extraction/check_integration.py
```

The original scripts require NumPy and SymPy. The extraction core and direct-count script use the standard library. The fresh synthetic generators require SymPy.

The optional atlas integration is:

```python
from geniustree import solve
answer = solve(47897, sieve_index_limit=0, minus3_blocks=0,
               two_square_steps=0, sum_search_window=(430, 446))
assert answer['sum_search']['pair'] == (211, 227)
```

Use `sum_search_max_blocks` and `sum_search_max_squares` to set explicit work limits. The CLI exposes `--sum-search-window LOW HIGH`, `--sum-search-max-blocks`, and `--sum-search-max-squares`. Existing profile fields and defaults retain their behavior; the new search runs when an explicit sum-search window is supplied.

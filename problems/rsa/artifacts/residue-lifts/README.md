# The Residue Engine: exact checks and measured evidence

[Paper](../../papers/residue-lifts/paper.pdf) · [Complete written proofs](../../papers/residue-lifts/paper.tex) · [Code, APIs, and reproduction](../../code/residue-lifts/)

These are the canonical records cited by the November 30, 2026 edition. Mathematical claims are proved in the paper. The finite audits check implementation behavior and declared ranges; timing results describe the recorded shared host.

## Records

| Record | Contents |
| --- | --- |
| [theorem_checks.json](theorem_checks.json) | Complete prime-power rows, direct unit-pair comparisons, lift multiplicities, compressed representations, signed intervals, CRT counts, rank checks, and source hashes. |
| [compressed_benchmark.json](compressed_benchmark.json) | Public RSA-280 and RSA-2048 inputs, nominal and effective periods, exact densities and full-interval counts, ranked selections, all measured phases, and memory. |
| [candidate_checks.json](candidate_checks.json) | Exact local rows, complete interval comparisons, 64 small balanced semiprimes with known labels, factor recovery, and honest budget/absence checks. |
| [candidate_benchmark.json](candidate_benchmark.json) · [candidate_summary.csv](candidate_summary.csv) | Combined summaries for scalar, segmented, and split-CRT reporting on identical finite windows. |
| [candidate_prime.json](candidate_prime.json) · [candidate_powers.json](candidate_powers.json) · [candidate_wider_prime.json](candidate_wider_prime.json) | Full public input manifests, raw three-round timings, complete output counts and hashes, amortization, and allocation samples for each base. |
| [adaptive_checks.json](adaptive_checks.json) | Exact equality of original and reduced predicates across 2,189 unit-product component cases and 144 complete intervals. |
| [adaptive_results.json](adaptive_results.json) · [adaptive_summary.csv](adaptive_summary.csv) | Original versus adaptive split-CRT preparation, identical complete outputs, challenge and kernel input manifests, costs, and memory. |
| [rounded-verification.json](rounded-verification.json) | Exact and uncertain supplied-hint intervals, independent bisection comparisons, small prime cases, large known-integer-factor controls, and source hashes. |

## Coverage

All recorded assertions pass. The theorem audit covers **5,981 complete prime-power product rows**, **2,974,553 ordered unit-pair evaluations**, and **94,193 parent lift checks**. The reporting audit covers **1,259 local rows**, **388 complete intervals**, and **192 recoveries** from 64 fresh small balanced semiprimes, with **384 budget and absence checks**.

Adaptive reduction is compared on **1,145,852 complete residue positions**, including 1,328 component cases that actually reduce. The timed studies add **405 original-reporter** and **252 adaptive** exact ordered-output comparisons. The rounded-hint audit includes **66,048 exact** and **16,224 uncertain** intervals, plus eighteen large known-integer-factor controls without a primality claim.

## Reading the measurements

The original kernel inputs have 32, 128, 512, 1024, and 2048 bits and are deterministic coprime odd integers, not asserted semiprimes. Each method reports every accepted integer in the same declared window. Candidate ordering and full output allocation are included in online time; every candidate’s exact integer verification is timed separately.

The adaptive challenge runs use the public RSA-280 and RSA-2048 integers. Reducing redundant components preserves the entire accepted integer set. No factor of either challenge is found. The compressed study counts survivors and selects a specified modular rank over a full declared interval; selection of a modular survivor does not identify the actual factor sum.

The rounded tests supply a hint generated from known integer factors, then validate the decoder. They do not demonstrate a method for computing that hint from the product alone.

CPython 3.12.14 ran on an Intel Xeon Platinum 8573C under Linux. Reporter and adaptive timings use CPU 0; compressed count/select timings use CPU 1. Both use three rounds on a shared virtual host. JSON distinguishes retained Python-object counts, traced fresh allocations, raw payload, and whole-process RSS. Those quantities have different scopes.

The cost ledger is `(T_build, T_setup, T_online, T_verify, S_index, S_peak)`. Amortization charges shared construction once and counts distinct inputs explicitly. Source hashes bind records to the relevant Python files. Reruns reproduce exact mathematical outputs but naturally change timings and allocation measurements.

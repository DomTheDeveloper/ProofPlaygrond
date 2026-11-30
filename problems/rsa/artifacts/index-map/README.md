# Evidence for One Product, Many Characters

This directory contains a fresh deterministic run of the [finite verifier](../../code/index-map/verify.py) for [the paper](../../papers/index-map/).

| File | Contents |
| --- | --- |
| [checks.json](checks.json) | Exact workload counts, modulo-31 fibers, counterexamples, elliptic-curve witness, measured durations, hardware, memory definitions, cost model, and file hashes. |
| [index-tables.json](index-tables.json) | Validated primitive-root indices for 7, 11, 13, 31 and 101. The value `-1` at residue zero means the discrete logarithm is undefined. |
| [semiprimes.csv](semiprimes.csv) | The 3,000 distinct small semiprimes used for the additional check, their factors for independent verification, assigned modulus, and public index. |

The exhaustive field check covers 11,180 unit pairs and 98,608 character cases, including trivial characters. General unit-fiber checks cover 1,160,877 ordered pairs across moduli 2 through 200. Every assertion passed in the recorded run.

These files are evidence of finite computations. The all-modulus claims rely on the paper's proofs. The original draft did not supply its claimed 3,000-case run; this publication supplies a new cohort with a precise generation rule and retained inputs. None of these computations is a large-RSA factorization experiment.

Run the command in [the code README](../../code/index-map/README.md) to regenerate the files. Timings and memory use depend on the environment; exact arithmetic counts and the table/CSV hashes should agree. The receipt's source hash identifies the precise verifier used.

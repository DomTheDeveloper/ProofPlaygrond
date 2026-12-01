# The Missing Sum: evidence for the November 30, 2026 edition

[Paper](../../papers/missing-sum/paper.pdf) · [Complete written proofs](../../papers/missing-sum/paper.tex) · [Verifier and cost model](../../code/missing-sum/)

## Recorded artifacts

- [verification.json](verification.json): full machine and interpreter record, source hash, input-manifest hash, exhaustive finite counts, exact witnesses, costs, and individual query results.
- [benchmark.csv](benchmark.csv): one row per synthetic input, including budget exhaustion and all measured phases.
- [inputs.csv](inputs.csv): the declared test inputs and their known factors, used only by the outer verifier.

All assertions passed. The independent finite tests cover 1,378 distinct odd-prime pairs up to prime 251, 5,512 sum/arithmetic-function decodes, 11,024 positive-degree power-sum decodes, 12,402 recurrence checks, 5,022 unit-product classes over moduli 1–128, and 1,688 nonzero classes across the odd primes through 127.

The 48 synthetic 20–40-bit balanced inputs include 24 close-prime cases and 24 separated-prime cases. The public-input solver factors 44; the four separated 40-bit cases return `unknown` at the 5,000-candidate limit. It visits 39,209 sums and performs 48 exact discriminant checks. The record preserves failures and makes no RSA-sized extrapolation.

The shared index contains 279 bytes of quadratic-residue flags. Its documented Python-object upper count is 1,408 bytes. Peak RSS is measured for the complete verification process, including the interpreter and records, rather than an isolated query.

The mathematical theorems are proved in the paper. These executable checks validate a finite domain and implementation; they are not a Lean proof or a proof of a complexity lower bound. All three numerical residue witnesses in the supplied draft are valid. The paper corrects the composite-ring root argument, the universal exception list, and the unsupported broader conclusions.

To reproduce the exact checks, run `python3 problems/rsa/code/missing-sum/verify.py` from the repository root. Timing values vary across runs. The archived record is the measured run cited in the PDF.

## Extraction follow-up

[Completed six-script replay and streaming extraction study](../missing-sum-extraction/) uses the existing residue machinery, gives complete local proofs, and records bounded public challenge windows with explicit costs.

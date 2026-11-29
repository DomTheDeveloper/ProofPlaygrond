# Sawtooth midpoints and the real-quadratic regulator

This collection follows the computation from the first certified 48-bit interval through the 2048-bit controls, the target-specific exclusions, and the fixed-field descent tests. Here **number 15** refers to the exact integer in [number-15.json](results/number-15.json). Its factors and first sawtooth direction remain unknown.

[Paper (PDF)](../../papers/sawtooth-regulator/paper.pdf) · [Markdown](../../papers/sawtooth-regulator/paper.md) · [IEEE LaTeX](../../papers/sawtooth-regulator/paper.tex) · [Lean proofs and open statements](../../lean/projects/sawtooth-regulator/) · [Python and replay](../../code/sawtooth-regulator/)

## Original experiments

| Study | Original package | What to look for |
| --- | --- | --- |
| Regulator evaluator | [fast_regulator_eval.zip](releases/fast_regulator_eval.zip) | Direct and interpolated kernels, moments, unit relations, exact endpoints, reduced ideals, class numbers, 21 completed jump cases through 112 bits |
| Twisted membership | [sawtooth_membership.zip](releases/sawtooth_membership.zip) | Ten local templates, Pascal plateaus and folded predictors, 8,192 labeled controls, public-input reruns |
| Coarse analytic midpoint | [Midpoint-experiments.zip](releases/Midpoint-experiments.zip) | Prime-power estimate, 23 supplied regulator intervals, 244 finite formula cross-checks, three probe orders and target budgets |
| Local interval certificates | [Sawtooth-midpoint-experiments.zip](releases/Sawtooth-midpoint-experiments.zip) | Original polynomial coefficients for all three cuts, short-window tangent tests, three forms and twist coverage |
| Prescribed quadratic descent | [Quadratic-descent-experiments.zip](releases/Quadratic-descent-experiments.zip) | Residual classes, 19 run records, seven control factor certificates, projection and batch gcd audits |
| Continued-fraction witnesses | [Continued-fraction-experiments.zip](releases/Continued-fraction-experiments.zip) | Nine structured full-size norm witnesses, three independent controls, ECPP chains and counting bounds |
| Exact parity | [Sawtooth-parity-experiments.zip](releases/Sawtooth-parity-experiments.zip) | 8,320 small cuts, all sixteen four-cut patterns, matching selected product observations and weighted lines |
| Structured recovery | [Sawtooth-2048-recovery-code-and-data.zip](releases/Sawtooth-2048-recovery-code-and-data.zip) | 29 mixed inputs, 24 distinct recovered products, 174 excluded residues, family transfer and one-quadratic suffix tests |

[Release hashes and member counts](releases.json) · [Standalone report SHA-256 values](report-hashes.json) · [All 434 original non-directory members, SHA-256 and editable-code mapping](members.tsv) · [Verification record](verification.json)

## Inspect the evidence

- [Independent regulator verification](checks/regulator-jumps.txt) rechecked all 21 completed class-number and regulator records and the strict coverage lower bound for number 15. The verifier recomputed the ideal checks and excluded all 3,492 possible prime indices for the final 112-bit identity.
- [Fresh 48-bit ratio certificate](results/ratio-48.json) gives the exact rational analytic interval, the independently produced unit interval, both endpoints of three times the former minus the latter, and the refined product interval. The computation receives only the integer and public fixed budgets.
- [Full decimal factor pairs and four-turn paths](results/recovered-factors.json) and [cohort totals](results/summary.json) distinguish twenty individual-product recoveries from four further recoveries using auxiliary products.
- [The 174 target residues](results/target-excluded-suffixes.json) are the union over thirteen slopes. The native searches supply exhaustive no-square records. The Lean theorem checks the finite residue list and its consequence under the recorded exclusions.
- [The three target polynomials and their coefficients](../../lean/projects/sawtooth-regulator/SawtoothRegulator/Bands.lean) have unconditional kernel proofs. They exclude all positive divisors at least the square root within the three stated bands. No assumption on the output of a lattice-reduction implementation enters these proofs.
- [Eight curve exclusions](../../lean/projects/sawtooth-regulator/SawtoothRegulator/Records.lean) rule out every rational parameter on every fitted curve by modular nonsquareness.

## Original reports

1. [Coarse analytic midpoint](reports/Midpoint-research.pdf)
2. [Local midpoint certificates](reports/Sawtooth-midpoint-certificates.pdf)
3. [Quadratic descent](reports/Quadratic-descent.pdf)
4. [Continued-fraction witnesses](reports/Continued-fraction-witnesses.pdf)
5. [Parity and 2048-bit trials](reports/Sawtooth-parity-and-2048-bit-trials.pdf)
6. [Structured 2048-bit recoveries](reports/Sawtooth-2048-recoveries.pdf)

The original packages and reports retain the dates, authorship, assumptions and timings of each experiment. Several experiments revisit the same controls. Counts from different studies must be read within their stated cohorts.


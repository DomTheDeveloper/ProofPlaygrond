# Sawtooth, factor bands and binary carries

The ten studies below use different targets. A ratio error is measured in units of q/p. A prefix hit requires every turn in that prefix to be correct. A carry hit can concern the relationship between two exponents while leaving either exponent unknown. Here q is the larger factor.

| Study | Evidence | Result or scope |
| --- | --- | --- |
| [Factor bands and paired size estimates](factor-bands/study.md) | [PDF](factor-bands/report.pdf) · [Supporting files](factor-bands/evidence.zip) | Ratio error, group identity, calibration and deterministic coverage by a list of estimates. |
| [Frozen prefix forecasts](prefixes/study.md) | [PDF](prefixes/report.pdf) · [Supporting files](prefixes/evidence.zip) | 4,937 of 5,000 first turns and 244 of 5,000 entire eight-turn prefixes were correct. |
| [Prime rows and numerical paths](tooth-paths/study.md) | [PDF](tooth-paths/report.pdf) · [Supporting files](tooth-paths/evidence.zip) | Equal comparison counts can lead to different rows. The labelled path identifies its leaf. |
| [Certificates for individual turns](turns/study.md) | [PDF](turns/report.pdf) · [Supporting files](turns/evidence.zip) | Public low-bit conditions, XOR relations and phase-conditioned turn scores. |
| [Shifted search cells and carries](shifted-cells/study.md) | [PDF](shifted-cells/report.pdf) · [Supporting files](shifted-cells/evidence.zip) | The learned rule chose all four opening turns on 5,805 of 10,000 fresh cases. |
| [Runs of exponent-bit relations](carry-runs/study.md) | [PDF](carry-runs/report.pdf) · [Supporting files](carry-runs/evidence.zip) | Every forecast in the chosen stretch held on 4,822 of 5,000 fresh cases. |
| [Joint carry checkpoints](checkpoints/study.md) | [PDF](checkpoints/report.pdf) · [Supporting files](checkpoints/evidence.zip) | An average of 9.95 selected relations per product held jointly on 4,750 of 5,000 cases. |
| [Pascal reflection](pascal/study.md) | [PDF](pascal/report.pdf) · [Supporting files](pascal/evidence.zip) | Two Pascal rows describe the conditional carry law in the uniform exponent model. |
| [One-bit midpoint witnesses](midpoints/study.md) | [PDF](midpoints/report.pdf) · [Supporting files](midpoints/evidence.zip) | Pairs differing in one product bit cross the fourth-bit midpoint. |
| [Limits of branch prediction](branch-limits/study.md) | [PDF](branch-limits/report.pdf) · [Supporting files](branch-limits/evidence.zip) | The optimal fourth-bit size score on the true 111 parent is 80.9893% with group identity and 73.9246% pooled. |

## What the accuracy figures measure

Each of five generators contributed 800 held-out products to the original ratio experiment. For an estimator with mean absolute error E and midpoint baseline B, the reported improvement is 100 × (1 − E/B). The pooled error fell from 0.14113 to 0.05782, a 59.0% reduction. The narrow-band cohort gained 89.3% and the unrestricted control gained 0.0%. The original score table, scoring code, fit parameters and calibration tables are in the factor-band supporting files. The [original experiment](factor-bands/original-study.md), [complete score table](factor-bands/scores.csv), [density figure](factor-bands/product-density.png) and [calibration results](factor-bands/calibration.md) can also be read individually. The follow-on PDF scores a distinct target, simultaneous relative error in a pair of size estimates.

## Which measurements determine a branch?

In A339116 the differences within row q are multiples of q. In a numerical bisection on an m-bit integer the complete transcript has m−1 turns, and a prefix h followed by turn b becomes 2h+b. The claim that q divides the comparison count fails already for q=11 and q=13 at three turns. The four 1,023-turn transcripts from the matched experiments are printed in [matched paths](matched-paths.txt). Each direction in those labelled transcripts uses the revealed q.

For odd residues modulo 2^(L+2), expressing each as ±5^E yields A+B=T modulo 2^L. The public exponent T constrains the XOR of the hidden exponents through binary carries. The probability law in the carry studies conditions independent uniform exponents on that sum. Its empirical evaluation scores generated primes separately.

The [carry-run proof](carry-runs/PROOFS.md) gives the Fibonacci bound and its relation to Stern’s diatomic sequence. The [checkpoint proof](checkpoints/PROOFS.md) derives the transition law for a selected set of positions. The [shifted-cell methods](shifted-cells/METHODS.md) specify how search predictions were frozen and scored.

## Formal statements and reproducibility

The [Lean index](../../lean/QUESTIONS.md) distinguishes checked theorems, definitions of open questions, and work still expressed as mathematical proofs in the reports. The branch module includes the transcript recurrence, comparison-count counterexamples and a single-threshold obstruction. The exact-direction specification requires a separately justified bit-operation cost model. General efficient recovery from an exact integer product remains open in this work.

The [source inventory](release-members.tsv) records each original archive, its SHA-256, each file’s SHA-256 and its location here. Supporting ZIPs preserve the source directory names, study protocols, small result tables, verification records and available scripts. Large per-product rows, nested input archives and some duplicate formats are kept in the original releases; their hashes are recorded. Some scripts therefore require the corresponding original inputs.

# Source-specific calibration of the 90% ratio intervals

The frozen model was calibrated on 500 fresh labeled observations per source. A second independent set of 500 per source measured coverage and arithmetic mean interval width (upper minus lower, in original ratio units). Both sets used the same five synthetic source distributions as the model-fitting experiment. The data audit found no repeated product between these sets or with the original 14,000 observations.

| Source | Fresh check cases | Covered before | Covered after | Width before | Width after |
|---|---:|---:|---:|---:|---:|
| A | 500 | 419 (83.8%) | 446 (89.2%) | 0.33104 | 0.34496 |
| B | 500 | 447 (89.4%) | 448 (89.6%) | 0.50619 | 0.50720 |
| C | 500 | 464 (92.8%) | 467 (93.4%) | 0.16942 | 0.17106 |
| D | 500 | 493 (98.6%) | 444 (88.8%) | 0.07901 | 0.07074 |
| E | 500 | 461 (92.2%) | 464 (92.8%) | 0.19717 | 0.19778 |
| Pooled | 2,500 | 2,284 (91.36%) | 2,269 (90.76%) | 0.25657 | 0.25835 |

Before calibration the source coverages ranged from 83.8% to 98.6%. After calibration the range was 88.8% to 93.4%. The largest width changes were widening for A and narrowing for D. Since the point estimate was frozen, the exercise assessed only uncertainty intervals.

## Method and guarantee

For a base interval with positive endpoints L,U and an observed ratio R, let w=max(log(U)-log(L),1e-14). Each calibration score is the larger of (log(L)-log(R))/w and (log(R)-log(U))/w. For each source, freeze the 451st smallest score t. The corrected log interval runs from log(L)-tw to log(U)+tw. The procedure replaces an inverted interval with its midpoint and clips endpoints to the known support [0,-log(z)], where z is the normalized product. Neither operation can remove a feasible true value already covered by the unmodified conformal set.

If a source's calibration cases and a new case are exchangeable conditional on the independently fitted base model, the 501 scores are exchangeable. Breaking ties at random would make the new score's rank uniform over 1 through 501. Using inclusive endpoints retains every case through rank 451, giving marginal coverage at least 451/501 (90.02%) for a fresh case in that source. This probability averages over the calibration sample and the new case. Coverage at a specific product value or in a particular realized sample of 500 may differ. Applying learned corrections to a different source distribution would require a separate exchangeability argument.

Reference for the split-conformal rank result: [Romano, Patterson and Candès (2019), *Conformalized Quantile Regression*, Theorem 1](https://candes.su.domains/publications/downloads/CQR.pdf).

## Reproduction

From this directory, run the following with Python, NumPy and SciPy installed. The two commands use the corresponding split in `private/labels.tsv`. The check command verifies the calibrator checksum before evaluating it. The frozen predictor and model are read from `../param/`.

```sh
python conformal.py fit
python conformal.py check
```

The full-precision results are in `coverage.csv`. The five corrections and the model checksums are in `calibrator.json`. The score and evaluation protocol were fixed in `plan.txt` before opening calibration labels. The corrections were frozen before evaluation labels were scored.

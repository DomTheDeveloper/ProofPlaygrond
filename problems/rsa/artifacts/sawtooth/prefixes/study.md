# Sawtooth search and factor-size prefixes

This is a retrospective audit of a frozen model on labelled, full-width 2,048-bit products of two 1,024-bit probable primes. The archive contains the new per-case forecasts and aggregate scores. The input generator archive is a separate file. [Factor-band-experiment.zip](https://chatgpt.com/library?file_id=libfile_fde3_f-aa0828c5c5848191aed0a44834cc6384_159a5c4b7628819190c5ee73172f29d9&account_id=personal)

## Reproduction

Use Python 3.10 or later and SciPy. From this directory, with the input archive at the indicated path, run

~~~sh
python audit_prefixes.py /path/to/Factor-band-experiment.zip rerun
python confirm_prefixes.py /path/to/Factor-band-experiment.zip rerun
~~~

The numerical results and the ordered per-case forecasts appear in the chosen output directory. Floating-point summation and gzip bytes can vary across runtime and compression-library versions. The recorded public-input and original model hashes are independent of those computations. See versions.txt for the environment used here.

## The question being scored

Let S = 2^1024 and Q be the larger prime divided by S. All primes have a leading 1 in binary. A depth d means d **additional** leading bits and identifies one of 2^d equal intervals in [1/2, 1). Its width is 2^(-d-1). Each interval is a consecutive set of prime teeth. This choice splits by numerical factor value. The earlier small-prime experiment split by the median prime row and credited a visit to the target prime. The present scores require only agreement with the d-bit prefix. The scripts use exact shifts on the labelled larger prime to establish the true interval.

The model uses the product and its anonymous generator group. The original model file and both primary public input files are checked against their existing SHA-256 digests. New predictions for the two primary splits are saved and hashed before loading factor labels for scoring. The historical factors calibrate the stopping rule, and the resulting thresholds are saved before opening the primary evaluation labels. The original archive and earlier summaries were available throughout this reanalysis. The exploratory interior rule was designed after viewing the primary prefix comparisons.

- **historical** has 800 cases in each of five groups, used here to calibrate the stopping thresholds.
- **fresh** is the primary evaluation, with 1,000 cases per group.
- **check** is a further 500 cases per group from the original interval-calibration study. Its predictions use the same fit and cutoffs. Its products were checked for disjointness from both main splits. Each factor pair is checked against its product.

## Three different uses of probability

**Greedy path.** Compare the posterior mass in the two children of the current interval, take the heavier child, and continue. This yields a single nested path. Each child's stored mass is its probability under the complete product-conditioned distribution. The code uses the lower child on a tie.

**Whole-prefix mode.** At each depth choose the grid cell with the highest posterior mass over the entire range. Optimal bins at different depths can have inconsistent parents. For an exact maximization it suffices to examine the cell containing the start of each active density segment, and the next cell. Between upward jumps the normalized-factor density is nonincreasing. If neither a cell nor its predecessor contains an upward jump, its predecessor has at least as much mass. Exhaustive scans through ten levels checked the shortcut on three public cases per group per split.

**Calibrated stopping.** The score is the model mass at the first wrong greedy interval, or zero if no error occurs through twenty turns. For each group and each model, the 721st smallest historical score among 800 sets the cutoff for a nominal 90% marginal coverage target. Return the deepest interval whose mass exceeds the cutoff, also retaining any leading bits that the elementary bound Q >= sqrt(N)/S forces. Lower confidence at later depths makes an error anywhere in the output equivalent to crossing the first-error threshold. With exchangeability within a group, this covers the entire reported prefix with marginal probability at least 721/801. Returning the empty prefix counts as correct and contributes zero bits. Tables include counts among nonempty outputs as well.

## Density and the band edges

Given z = N/S², the logarithm of a component's designated factor is uniform over the log of its feasible interval in the continuous size model. Components are mixed after conditioning on full width within each component, exactly as in the original generators. A component [a,b] with mixing weight w contributes joint density w/[v (b - a - 0.5 log(b/a))] at larger factor v from each feasible assignment of the two factors. Its two support segments for v are [max(a,sqrt(z)), b] and [max(sqrt(z),z/b), min(1,z/a)] when nonempty. The algorithms use the logarithmic interval mass and all fitted components, including the 0.001 background component when present.

The edge diagnostic evaluates the original single-narrow-band law D. It tests real feasibility in either orientation using exact integer and rational comparisons. The reported proportion of the predicted bin overlapping the true support is its length on the normalized linear size axis. Expected hits sum conditional interval probabilities. The point labelled interior is the geometric midpoint of the widest plateau at maximum fitted log-factor density, with ties resolved toward the lower interval. True-model predictions in the diagnostic use disclosed source parameters as an oracle benchmark.

## Output tables

| File | Contents |
|---|---|
| fixed_depth.csv | Primary results at depths 1–20 by source and fit. Includes both path rules, paired counts and changes of parent between adjacent optimal depths. Model-mass fields are sums of probabilities, expressed as expected hits. |
| stopping.csv | Primary coverage, lengths, deterministic size baseline and nonempty-result counts. Wilson intervals are descriptive. |
| calibration.json | Historical cutoffs by group and model. |
| confirmation.csv and confirmation_stopping.csv | Held-out replication of the learned path rules and the unchanged stopping thresholds. |
| narrow_edge_check.csv | Primary and confirmation audit for the single narrow band, including impossible and partially overlapping bins, hit counts and probability sums. |
| continuous_bounds.json | Analytic peak-density constants and coverage bounds at selected depths. Both constants were checked by independent numerical integration. |
| forecast_freeze.json and confirmation_freeze.json | Input and forecast digests. |
| *_prefixes.jsonl.gz and confirmation_forecasts.jsonl.gz | Per-case frozen predictions keyed by the SHA-256 digest of the decimal product. Indices start at zero at each depth. |

## Papers

- Thomas Mortier, Alireza Javanmardi, Yusuf Sale, Eyke Hüllermeier and Willem Waegeman. *Conformal Prediction in Hierarchical Classification with Constrained Representation Complexity*. AISTATS 2026. [Proceedings](https://proceedings.mlr.press/v300/mortier26a.html)
- Michael Dinitz and Bob Dong. *Tree Search With Predictions*. May 2026 preprint. [Full paper](https://arxiv.org/html/2605.27490v1)
- Dariusz Dereniowski, Aleksander Łukasiewicz and Przemysław Uznański. *Noisy (Binary) Searching: Simple, Fast and Correct*. STACS 2025. [Proceedings](https://doi.org/10.4230/LIPIcs.STACS.2025.29)
- Jan Johannes and Maximilian Siebel. *Linear Functional Estimation under Multiplicative Measurement Error with Unknown Error Distribution*. November 2026 preprint. [Abstract](https://arxiv.org/abs/2611.12516)
- Isaac Rudich and Louis-Martin Rousseau. *Deterministic Factoring in Time N^{o(1)}*. October 2026 preprint. The prefix-counting construction underlies the subsequent quantitative result. [Paper](https://hexagonmath.org/2610.00600v1)
- Joseph M. Shunia. *An Improved Subexponential Bound for Deterministic Integer Factorization*. November 2026 preprint. Theorem 1 and Lemma 4 state an exact divisor-prefix count and a subexponential deterministic upper bound. The formal proofs were not replayed in this audit. [Paper](https://hexagonmath.org/pdf/2610.00711v1)
- Joseph M. Shunia. *Deterministic integer factorization from abundance decisions*. November 2026 preprint. Theorem 1.2 gives a polynomial-time construction of an abundance query for a divisor-sum threshold. [Paper](https://arxiv.org/html/2611.34242v1)
- Pantelimon Stănică. *Improved deterministic integer factorization by quadratic-image sieving*. November 2026 preprint. The abstract reports exact exclusions for an auxiliary arithmetic search and a bit-time bound with leading exponent 1/5 in N. [Paper](https://arxiv.org/abs/2611.06580)

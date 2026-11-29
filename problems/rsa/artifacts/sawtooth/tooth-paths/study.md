# Sawtooth paths, multiple branches and uncertain band endpoints

Dated 28 November 2026. This is a retrospective analysis of archived, generated 2,048-bit semiprimes and a separate mathematical calculation for continuous random sizes. All inputs, frozen predictions, aggregate results and four runnable programs accompany this file.

## Reproduce

Use Python 3.10 or later with NumPy, SciPy and mpmath. The reference environment used NumPy 2.3.5, SciPy 1.17.0 and mpmath 1.3.0. Start in the extracted directory and run the following commands.

~~~sh
python branch_study.py inputs/Factor-band-experiment.zip inputs/Sawtooth-prefix-audit.zip rerun
python band_uncertainty.py inputs/Factor-band-experiment.zip rerun
python endpoint_test.py inputs/Factor-band-experiment.zip rerun
python tooth_paths.py rerun --experiment inputs/Factor-band-experiment.zip
~~~

The two input ZIPs are byte-for-byte copies. The first contains the original 19,000-product experiment and a subsequent 5,000-product evaluation. The second supplies earlier one-branch results for regression checks. The new scores use 10,000 original unlabelled training products (2,000 per group), 4,000 former test cases to calibrate search thresholds, then three disjoint archived evaluation splits of 5,000, 2,500 and 2,500. All 14,000 calibration and evaluation IDs are cross-checked for disjointness. The final 2,500 had previously calibrated a different interval procedure and were unused in the earlier prefix audit. This is a new analysis of existing cases. Previous aggregate findings were available when this reanalysis was designed. Small numerical differences across implementations, numerical libraries or hardware can affect almost-tied predictions or file hashes.

## Prime rows and size paths

With q denoting the larger prime, the OEIS triangle A339116 lists all products p q with p < q in increasing q and then p. The maximum entry in row q is q times the preceding prime. These tips give A006094. Differences of heights within a row are multiples of q. A conventional comparison count measures visits to pivot rows. In the first eleven rows from 3 to 37 (inclusive), binary search with a lower midpoint visits four rows for 91 and four for 115. The true paths separate at the very first prime pivot, 17. Both products lie between tips 77 and 143. With all 66 labelled products in this finite triangle, only the row q=3 gives a comparison count divisible by its larger factor. The search uses the known row only as ground truth to audit the alleged identity.

For numerical bisection on all integers of a fixed binary length m, let b_i be the true branch (0 for left, 1 for right). With H_0=1 and H_i=2 H_{i-1}+b_i, induction gives H_i=floor(q / 2^(m-1-i)). The leaf label H_(m-1) equals q. The turn count m-1 is fixed for full-depth bisection. Thus a transcript that includes directions contains information missing from a bare count. Prime-rank bisection and numerical size bisection are different trees. The definitive numerical path of each of the 24,000 archived products is recorded after the predictive work, using its known factor label. Every final turn is right because all the factors are odd. Knowledge of that last turn leaves the parent interval undetermined.

## Forecasts with several surviving paths

Let S=2^1024, z=N/S² and v=q/S. Depth d divides [1/2,1) into 2^d cells of width 2^(-d-1), so d measures new bits beyond the leading one. Each cell contains a consecutive set of prime rows. Only numeric bins, with no prime-rank calculation, are scored at full size. A forecast depends on z and the archived anonymous source label.

For a single factor-size band [a,b] paired with an independent uniform companion on [1/2,1], conditioning on full product width requires z≥1/2. Let A(a,b)=b-a-(1/2)ln(b/a). An accepted component of weight w contributes joint density w/[v A(a,b)] over each nonempty v-interval [max(a,√z), b] and [max(√z,z/b), min(1,z/a)]. Sum both orientations, integrate and normalize at the observed z to obtain conditional probabilities. The original learned model and the unrestricted control use these same formulas.

At each depth the retained children with greatest probability form a union of at most K cells for K=1,2,4,8. Retained unions shrink monotonically down each tree. At each budget the mass of the first incorrect union is the calibration score, or zero for paths surviving through depth 20. For each group the threshold is the 721st smallest of 800 historical scores. At evaluation return the deepest union with mass strictly larger than this cutoff. A narrower guaranteed cover of [√z,1) can replace it. Exchangeability within each group gives marginal coverage at least 721/801 for each separately calibrated budget, with conservative behavior for ties. This property applies to each rule individually. Results do not calibrate a procedure that chooses its budget retrospectively for each product.

The information credited to a depth-d list of k cells is d−log2(k), the negative base-two logarithm of the fraction of the original numeric interval retained. It measures precision by interval width. It makes no assertion that all returned bits are individually correct or that any specific factor can be recovered. In the second evaluation, K most likely cells globally are also scored at each fixed depth. Their parents can change with depth. Equal-width comparisons pair one cell at depth d with up to K at depth d+log2(K). They are distinct from calibrated stopping. The program tests the global-ranking shortcut against exhaustive ranking through depth ten on two products per group and split.

## Why endpoints change predictions

In the single narrow-band group, estimate a pair (a,b) from its 2,000 unlabelled training products. Its density for z≥1/2 is f_ab(z)=max(0,ln(b/max(a,z)))/A(a,b). Use a uniform prior on ordered pairs of endpoints from a grid. Two grids are reported. The first uses the disclosed generator design lattice 1/2048, without giving the fitted model either true endpoint. A finer sensitivity grid uses 1/4096 steps offset by half a step, with the range boundaries appended. This excludes both true endpoints. The single-band assumption is supplied for this retrospective diagnostic. The most likely pair is a control on each grid.

With training posterior weights ω_ab, form φ(x)=Σ ω_ab 1_[a,b](x)/A(a,b) and its integral F(x)=∫_(1/2)^x φ(t)dt/t. For √z≤l≤u≤1 the unnormalized predictive mass over [l,u] is F(u)−F(l)+F(z/l)−F(z/u). This expression weights each candidate band by its likelihood for the new product as well as by its training posterior. The cell with largest such mass is the single guess. The code verifies these integrals against direct mixture integrals. A uniform fallback for zero predictive density was invoked zero times in all reserved, primary and repeat predictions. True-band feasibility is evaluated afterward by rational comparisons against both factor orientations. A feasible interval still contains many candidate values.

For a true narrow band define H=∫sup_v f(z,v) dz, using the accepted joint density. A list of K cells at depth d has total width at most K / 2^(d+1). Integrating its probability bounds average correct-prefix probability by min(1,H K / 2^(d+1)) for any rule based on z and the known source. In this specific band a=1457/2048, b=1511/2048 and
H=[(a²−1/2)/a + 4(b−a) + b ln(1/b)]/A(a,b)=41.41879246.
The three terms integrate the maximum density on z-intervals [1/2,a²], [a²,b²] and [b²,b]. At depth ten a single cell therefore has average success at most 2.022402% in the continuous source. For eight cells the bound is 16.18% at that depth. Exact arithmetic divisibility has additional information outside this model.

Conditional on one band, the support for the larger size begins at a single lower boundary. If √z lies in the band, both orientations start at √z. Otherwise only one orientation contributes. The density decreases as 1/v between its downward jumps. After the first partially filled grid cell, successive cell masses can only decrease. A best K-cell list can therefore be chosen contiguous for this one-band law. Mixtures with separated bands can have distinct peaks. Grid alignment can benefit a list even for a single band.

## Distinguishing two generators statistically

Give the estimator the exact lower endpoint a and only two possible upper endpoints b or b+h, equally likely. For n independent retained continuous product sizes, define ρ=∫sqrt(f_b f_(b+h)). Cauchy–Schwarz bounds total variation by sqrt(1−ρ²) for one observation. Independence gives affinity ρ^n for n observations. With equal priors the optimal test has success (1+TV)/2, and therefore success ≤(1+sqrt(1−ρ^(2n)))/2. A necessary sample size for 90% average success is ln(0.36)/(2 ln ρ). The coded integers are conservative lower bounds, using interval arithmetic on the lower end of ρ.

Put u=ln((b+h)/b), W=ln(b/a), X=asinh(sqrt(W/u)). For unnormalized product profiles, the integral I of the squared difference of square roots is the sum of
1. (a−1/2) [u/(sqrt(W+u)+sqrt(W))]² over the plateau,
2. (b u²/2) times ∫_0^X (1−exp(−4x))exp(−u sinh² x) dx over the common taper, and
3. h−bu over the upper endpoint tail.

The taper substitution is ln(b/z)=u sinh² x. After normalization,
1−ρ=[I−(sqrt(A(a,b+h))−sqrt(A(a,b)))²]/[2 sqrt(A(a,b+h) A(a,b))].
The tangent 1−t and chord 1−(1−exp(−W))t/W bound exp(−t) on [0,W]. Their integrals against the remaining factor reduce to elementary expressions. The script encloses the bounds in mpmath interval arithmetic and checks against independent high-precision quadrature through depth 32. As h decreases, X=O(log(1/h)), so 1−ρ=O(h² log(1/h)). With h=2^(−d−1) a necessary sample count for fixed 90% success is Ω(4^d/d) for this continuous family. Depth ten separates adjacent endpoints on the actual design grid. Finer depths model hypothetical finer endpoint grids. The probability bound concerns identification of a generator from many products. It has no implication for the complexity of factoring an exact integer.

The simulated check draws from the continuous model at depths ten and twelve, 5,000 independent batches under each hypothesis at each depth. Each batch contains 2,000 accepted products. A likelihood-ratio decision rule uses the two true candidates. A 95% Hoeffding half-width is 1.36 percentage points for each pooled estimate. Continuous simulation, the continuous probability bounds and prefix forecasts on the archived integers are reported separately.

## Files

- `results/stopping.csv` gives fit and unrestricted controls by split, group and branch budget. The geometric reference is the tightest dyadic cover of the known size interval at the corresponding budget.
- `results/fixed_depth.csv` and `results/equal_width.csv` include hits, paired discordance (equal-width table) and fully specified denominators for all reported depths and budgets.
- `results/*_branches.jsonl.gz`, `freeze.json` and `cutoffs.json` contain product-ID keyed forecasts, digests and calibration thresholds. Within each record, `beam` is ordered by budget 1,2,4,8, then by depths 1–20. Each entry pairs the retained cell indices with their total model probability. The `global` list contains the best eight indices where available. `geom` stores depth and number of cells for each budget.
- `results/band_cells.csv`, `band_fit.json` and `*_band_cells.jsonl` document the endpoint fits, per-case forecasts, exact feasibility, correct guesses and paired comparisons.
- `results/labelled_size_paths.csv.gz` records all 1,023 true L/R choices for each of the 24,000 archived products, keyed by the hash of its decimal N. It includes the frozen learned first 20 turns and the number correct before the first error for all 14,000 nontraining cases. These are labelled reference paths derived from the supplied larger factor. `size_path_summary.json` counts cases by split and verifies the final-turn parity.
- `results/endpoint.json` gives the two-generator test bounds, an independent numerical check and the simulations. `small_tooth_paths.csv` and `small_tooth_summary.json` give the prime-row and numerical paths for 66 small semiprimes.
- `SHA256SUMS` covers the bundled report, both input archives, programs and all data tables.

## Research references

- OEIS A339116 (squarefree semiprimes grouped by larger prime) and A006094 (products of successive primes). [Triangle](https://oeis.org/A339116) · [Tips](https://oeis.org/A006094)
- Gao, Shan, Srinivas and Vijayaraghavan (ICML 2025) study prediction-set volume under a fixed interval budget. The present audit borrows their volume criterion and measures it in binary digits. [Proceedings](https://proceedings.mlr.press/v267/gao25k.html)
- Mortier, Javanmardi, Sale, Hüllermeier and Waegeman (AISTATS 2026) study calibrated prediction sets formed from nodes in a hierarchy. Here each hierarchy is a tree of factor sizes with a cap on live paths. [Proceedings](https://proceedings.mlr.press/v300/mortier26a.html)
- Jan Johannes and Maximilian Siebel (November 2026 preprint) study estimation of latent distributions and functionals from products of independent positive variables. The present restricted band model has an explicit elementary likelihood and includes full-width selection. [Abstract](https://arxiv.org/abs/2611.12516)
- Isaac Rudich and Louis-Martin Rousseau (October 2026 preprint) use exact counts of divisors with given leading bits. Joseph M. Shunia (November 2026 preprint, Lemma 4) gives a claimed deterministic bound of 2^O(n/√log n) for an n-bit input and polynomial space for such a count. The comparison here concerns the mathematical predicate. The published formalizations were not rerun. [Rudich and Rousseau](https://hexagonmath.org/2610.00600v1) · [Shunia, Lemma 4](https://hexagonmath.org/pdf/2610.00711v1)
- Carnegie Mellon, *10/36-702: Minimax Theory*, lecture notes. The interval calculation specializes the standard two-point testing inequality and product-affinity relation. [Notes](https://www.stat.cmu.edu/~ryantibs/statml/lectures/minimax.pdf)


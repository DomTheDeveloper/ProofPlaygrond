# Learning factor-ratio distributions from unlabeled products

## Experiment

The main test uses 14,000 independently generated full-width 2,048-bit products. Each factor is a distinct, 1,024-bit GMP probable prime. There are five anonymous source groups, each with 2,000 unlabeled training products and 800 held-out products. The groups are balanced by design. Within a source, one factor comes from an unknown band or mixture of bands, and the cofactor is sampled independently from the full interval; draws are conditioned on full product width. The designated factor can be either larger or smaller. Models know the sampling family and batch membership. Factor values, band endpoints and source identities were withheld until the per-product forecasts were frozen.

Let q be the larger factor, p the smaller, R=q/p, and z=N/2^2048. The unrestricted reference for mean absolute ratio error is the geometric midpoint of the feasible ratio interval, z^(-1/2). A prediction for the larger factor follows from sqrt(N times predicted R).

## Main findings

| Sampling distribution | Midpoint mean absolute ratio error | Blind fitted bands | True source parameters | Reduction |
|---|---:|---:|---:|---:|
| A. Narrow band with broad overlapping component | 0.17045 | 0.03975 | 0.03861 | 76.7% |
| B. Unrestricted | 0.14481 | 0.14481 | 0.14481 | 0.0% |
| C. Wider band | 0.09624 | 0.04601 | 0.04536 | 52.2% |
| D. Narrow band | 0.18378 | 0.01973 | 0.01968 | 89.3% |
| E. Separated bands | 0.11040 | 0.03880 | 0.03826 | 64.9% |
| Equal-weight overall | 0.14113 | 0.05782 | 0.05734 | 59.0% |

The paired, group-stratified bootstrap interval for the overall reduction is 57.6%–60.3% (4,000 bootstrap resamples of the held-out products; conditional on training). A direct decreasing-density fit gave 0.05859 error. A grid mixture gave 0.05973, 0.05879, and 0.05838 error using 100, 500 and 2,000 unlabeled training products per group. One prespecified fitted model used a fixed 0.001 unrestricted background to handle new products outside fitted bands. The pooled model, with equal source sampling weights and no source ID at prediction time, reached 0.11644 error, a 17.5% reduction.

On the same 4,000 products, the blind bands predicted the ratio within 1% on 22.35%, and the larger factor within 1% on 42.10%. Midpoint results were 5.35% and 9.75% respectively. The unconditional larger-factor figure uses the error of sqrt(N times predicted R). On Group B both ratio predictors scored 6.0% within 1%. The 90% intervals from the initial blind fit covered 91.30% overall, ranging from 84.50% in A to 98.75% in D. Consult the separate fresh calibration check below.

Group D gives a concrete recovery of a sampling band. The blind band estimate was approximately [0.7099, 0.7390] in units of 2^1024. The generator used [1457/2048,1511/2048), about [0.7114,0.7378). The oracle uses the generator parameters only; it receives neither the actual component per product nor any true factors.

## How product shape gives a ratio forecast

Scale each factor by 2^1024. Write h(x) for the density of the designated factor and take the other factor uniform on [1/2,1]. For an observed normalized product z≥1/2, the marginal product density g(z) is proportional to the integral of h(x)/x from z to 1. The conditional distribution of the designated factor has density proportional to the same integrand on [z,1]. The event R≤r restricts this factor to [sqrt(z/r), sqrt(zr)]. Subtracting the marginal product densities at the two endpoints gives the conditional probability directly:

    P(R ≤ r | z) = [g(sqrt(z/r)) − g(sqrt(zr))] / g(z),   1 ≤ r ≤ 1/z.

Setting the left side to 1/2 gives the median; 0.05 and 0.95 give the interval endpoints. The formula also applies to a mixture conditioned separately within each component because the density difference is linear and the product likelihood updates mixture weights. The identity is exact for this continuous size model. The generated integer prime products test its numerical accuracy. A dependent cofactor or a different sampling mechanism can change the conditional ratio law. A pair of correlated continuous factors z^a and z^(1−a), 0<a<1/2, illustrates how the same product distribution can coexist with very different ratio laws outside this model.

## Limits and deterministic interval coverage

With two independent uniform factors, log R at a fixed z is uniform from 0 to −log z. This gives an exact continuous benchmark for maximum one-guess accuracy within ordinary relative tolerance e. Put w=log((1+e)/(1−e)), D=(1−log 2)/2. The success probability, averaged over products conditioned on full width, is [1−exp(−w)−w/2]/D for w≤log 2, and one otherwise. For e=1%, this is 6.38850043%. The harmonic mean of the conditional support endpoints attains the maximum. For the larger factor the same probability uses 2w, yielding 12.52142659% at 1%. These limits concern continuously modeled sizes. The exact integer N specifies its unique prime pair.

For a guaranteed list of estimates on any interval [l,u], use K equal-width cells in log space and return the harmonic mean of each pair of endpoints. The nearest candidate's worst ordinary relative error is (s−1)/(s+1), where s=(u/l)^(1/K). A single estimate at relative tolerance e covers log-width log((1+e)/(1−e)); this proves optimality for the continuum. With the factor interval [sqrt(z),1] and ratio interval [1,1/z], respectively, the worst-case counts at 1%, 0.1%, and 0.01% are 18/35, 174/347, and 1,733/3,466. The 1% factor-list property held on all 4,000 tested products. The worst nearest-candidate error seen was 0.99604%. Selecting the correct candidate requires additional information. Example 15 uses nine estimates; the second fell 0.687% from the supplied larger factor. Forecasts rounded to ordinary precision cannot identify the exact 1,024-bit factor.

## Reproduction

Use Python 3.11+ with NumPy 2.x, SciPy with optimize.isotonic_regression, and Matplotlib for the figure. The original runs used NumPy 2.3.5 and SciPy 1.17.0. The source generator requires GMP, a C++17 compiler and OpenMP. The archive includes generated records and outcomes so regeneration is optional. The inputs and frozen forecasts used in scoring are preserved. In a newly extracted copy, run the following from this README's directory.

~~~sh
python private/oracle.py public_test.tsv private/oracle_test.tsv
python private/conditional_risk.py
python scoring/score.py
python scoring/example15.py
python scoring/plot_product_density.py
~~~

To reproduce training, run these commands in a separate extracted copy. They overwrite the predictions in that copy.

~~~sh
OPENBLAS_NUM_THREADS=1 python param/fit.py public_train.tsv public_test.tsv param
python -c "from pathlib import Path; import nonparam.fit as m; m.ROOT=Path.cwd(); m.OUT=m.ROOT/'nonparam'; m.main()"
python direct/predict.py
python scoring/no_group.py
python scoring/score.py
~~~

scoring/scores.csv contains per-source and overall scores, intervals and coverage. private/DATASET.md documents the original generation and uniqueness checks. private/validation.json logs cross-run checks. The prediction hashes are in each method's directory. Group validation assesses prediction on subsequent products from the same generator. The measured gains do not establish a computational speedup for exact integer factorization.

## Separate 5,000-product interval check

We generated another 500 calibration and 500 evaluation products per source and verified disjointness from all 14,000 earlier cases. The point predictor and the 5th/95th percentile model stayed frozen. The calibration step uses known calibration ratios to estimate one signed interval-width adjustment per source in log coordinates. It uses the 451st order statistic out of 500; by exchangeability, the resulting interval covers a fresh outcome with probability at least 451/501, marginally within the source over the random calibration and future observations. See calibration/plan.txt for the score definition and clipping details.

On the 2,500 independent evaluation products, coverage moved from 91.36% to 90.76% for a 90% target. The between-source range moved from 83.8%–98.6% to 88.8%–93.4%. Mean interval width in ratio units increased from 0.25657 to 0.25835. The biggest adjustments were widening A (83.8% to 89.2% coverage) and narrowing D (98.6% to 88.8%). This adjusts reported uncertainty. Ratio point-error values in the main test refer to the original blind medians. Both phases combined contain 19,000 products with 38,000 distinct probable primes.

### Related work

- Y. Vardi, “Multiplicative censoring, renewal processes, deconvolution and decreasing density: Nonparametric estimation,” Biometrika 76 (1989), 751–761. A related statistical model observes a latent value multiplied by an independent uniform variable. https://academic.oup.com/biomet/article-abstract/76/4/751/254562
- Y. Romano, E. Patterson and E. Candès, “Conformalized Quantile Regression,” NeurIPS 2019. https://proceedings.neurips.cc/paper_files/paper/2019/hash/5103c3584b063c431bd1268e9b5e76fb-Abstract.html

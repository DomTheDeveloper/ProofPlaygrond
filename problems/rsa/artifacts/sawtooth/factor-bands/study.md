# How many guesses does it take to estimate both prime factors?

For the single narrow generator, **two candidate pairs guarantee that one pair is within 1% of both actual primes**. Each pair multiplies to the observed $N$ in the real numbers. The estimate centers come from the original unlabeled fit. The guarantee follows from checking that the generator's actual band is inside the region covered by those centers. The same construction takes four pairs for the separated bands and five for the wider band.

On 5,000 new products, a freely placed single estimate hit the 1% target 2,154 times (43.08%) and equaled the larger integer factor zero times. Under the corresponding five continuous source laws, weighted equally with known group identity and exact source parameters, the best possible one-guess success rate is 43.81%.

## The 1% lists

Throughout, $p<q$, $S=2^{1024}$ and $z=N/S^2$. Both factors have 1,024 bits and the product has 2,048 bits. Relative error means $|\hat q/q-1|$.

| Source | Smallest worst-case list with known supports, in the continuous model | New test, one learned guess within 1% | Check of the list using learned centers |
|---|---:|---:|---|
| Narrow band D | 2 | 617/1,000 | 1,000/1,000 with two |
| Two separated bands E | 4 | 544/1,000 | 1,000/1,000 with four |
| Wider band C | 5 | 309/1,000 | 1,000/1,000 with five |
| Narrow band inside broader band A | 11 | 560/1,000 | The count uses the actual broader support |
| Unrestricted B | 18 | 124/1,000 | General deterministic cover |

The count column applies both to larger-factor estimates and to pairs constrained to multiply to $N$ with both coordinates within 1%. Every upper bound also holds for the integer products under the stated support assumptions. The matching lower bounds concern covering every factor size allowed by the continuous model at a fixed product size. The exact integer product and primality constraints can provide additional information. Both versions of the learned-center lists also covered all 800 earlier test products in each of C, D and E.

### Why two estimates suffice

Let $x$ be the normalized designated factor. The larger normalized factor is $Q=\max(x,z/x)$. For $u=\log x$ and $m=\tfrac12\log z$,

$$\log Q=m+|u-m|.$$

The absolute value is 1-Lipschitz. Moving a proposed $\log x$ by at most $h$ moves the resulting $\log Q$ by at most $h$, including when the identity of the larger factor switches.

For a product-consistent pair, let $b_0=1.01$ and $c=\sqrt{\hat a\hat b}$ be the geometric center of the fitted band. Place $k$ designated-factor guesses at $x_j=c b_0^{2j+1-k}$, for $j=0,\ldots,k-1$. For each, return the ordered real pair

$$ (\hat p_j,\hat q_j)=S\,\mathrm{sort}(x_j,z/x_j). $$

Every actual designated factor in $[c b_0^{-k},c b_0^k]$ is within a multiplicative factor of $b_0$ of one midpoint. Its cofactor obeys the same bound because both pairs multiply to $N$. Sorting the two coordinates preserves the bound on each coordinate. Thus both relative errors are at most 1%. For D, the two designated guesses are $c/1.01$ and $1.01c$. Their covered interval is $[0.7100217382,0.7388514679]$, which contains the actual $[0.71142578125,0.73779296875)$. The exact verification works with squared rational values and checks both coordinates with the same list entry.

### A single-coordinate version

Put $e=0.01$, $d=(1+e)/(1-e)=101/99$ and $w=\log d$. For a fitted component $[\hat a,\hat b]$ let $c=\sqrt{\hat a\hat b}$. A budget $k$ covers the designated interval $[c d^{-k/2},c d^{k/2}]$. Its $k$ equal log-cells have midpoints $x_j=c d^{j-(k-1)/2}$ for $j=0,\ldots,k-1$. Return the estimates

$$\hat q_j=S\sqrt{1-e^2}\,\max(x_j,z/x_j).$$

For a factor in the designated interval, some $\log x_j$ lies within $w/2$ of $\log x$. The Lipschitz inequality and $\sqrt{1-e^2}\,\exp(\pm w/2)=1\pm e$ give $(1-e)q\le\hat q_j\le(1+e)q$. These are real-valued size estimates. Their squares are rational with the stored band centers, so containment and every observed success were checked with exact rational comparisons.

In D, the two fitted cells cover $[0.7099507360,0.7389253605]$ in units of $S$. The actual source interval is $[0.71142578125,0.73779296875)$. The fitted model assigned a 0.001 background probability to unrestricted values. Certification here uses the actual sampling support. An empirical fit by itself cannot certify that a future generator draw will stay inside its apparent band.

### Why the five counts are sharp

One estimate covers log-width $w$ at ordinary relative tolerance $e$. A single interval whose endpoints have ratio $s$ therefore requires $\lceil\log(s)/w\rceil$ estimates when all its points must be covered. Equal log-cells with harmonic-mean estimates attain that count. A designated band $[a,b]$ maps to an interval of log-width at most $\log(b/a)$ by the Lipschitz inequality.

- **D and C.** At $z=1/2$ both bands lie above $\sqrt z$, so the larger factor ranges over the entire designated interval. Its width requires two or five estimates respectively.
- **E.** Each of the separated intervals requires two estimates at $z=1/2$. In larger-factor coordinates their multiplicative gap exceeds $101/99$. One estimate cannot cover a point in both intervals at that product size.
- **A.** The broad interval $[a,b]=[1391/2048,1778/2048]$ contains the narrow component. When $1/2\le z\le a$, the root $\sqrt z$ lies inside $[a,b]$, so the ratio of the largest feasible $Q$ to the smallest is $\max(b/\sqrt z,\sqrt z/a)$. When $z\ge a$, that ratio is at most $1/\sqrt a$. The overall maximum is $b\sqrt2$, reached at the left endpoint, which requires eleven guesses.
- **B.** The larger factor lies in $[\sqrt z,1]$ in units of $S$. The maximum endpoint ratio is $\sqrt2$, giving eighteen guesses.

The lower bounds persist for $z$ just above $1/2$ because the relevant width inequalities at $1/2$ are strict. For a pair constrained to multiply to $N$, the two relative errors are simultaneously at most $e$ exactly when $\hat q/q$ lies in $[1/(1+e),1+e]$. Replacing the width $w$ with $2\log(1+e)$ gives the same five integer counts. The three fitted-center certificates were derived after the primary one-guess analysis and proved against the generator specifications. Their validity does not depend on the sampled hit rates.

## Picking one entry

The frozen mixture gives a piecewise-linear conditional CDF $F$ for $T=\log(q/\sqrt N)$. A log-position $t$ hits if the truth lies between $t-\log(1+e)$ and $t-\log(1-e)$. Its probability is the difference in $F$ at these endpoints. The maximum occurs at a translated CDF breakpoint or on a flat interval. The predictor tests all such breakpoints and breaks ties toward the old median. This is the fixed-length modal interval on a log scale. [Brehmer and Gneiting, *Bernoulli* (2021)](https://doi.org/10.3150/20-BEJ1298)

Across the five equally represented sources, the original median hit 42.04% on the new draw. The new one-guess result improved this by 1.04 percentage points, with a paired, source-stratified 95% bootstrap interval of 0.42 to 1.66 points, conditional on the original fit. On the previous 4,000 test products the corresponding rates were 42.10% and 42.625%. The older median's ratio-MAE reduction was reproduced at 59.03% on the original set and measured at 60.94% on the new draw. That reduction uses a different target and metric.

| Guesses selected from the original deterministic cover | New hits within 1% | Previous test |
|---|---:|---:|
| 1 | 42.62% | 40.375% |
| Up to 2 | 67.30% | 66.45% |
| Up to 3 | 77.78% | 75.65% |
| Up to 5 | 88.74% | 87.825% |
| Up to 9 | 95.98% | 95.675% |
| Complete cover, up to 18 | 100.00% | 100.00% |

Each budget maximizes the fitted probability of the union of the selected hit intervals on the old grid. The optimal subsets for successive budgets can differ. The fresh one-entry grid gain over the median was 0.58 points, with a paired interval of -0.70 to 1.84 points. On the earlier set this particular change reduced hits by 1.725 points. Directly placing the one estimate gave a gain on both sets. Removing group identity from that predictor reduced fresh success from 43.08% to 29.22% with equal source priors. Predicting the identity of the single nearest old cell, a different task from landing within 1%, succeeded on 40.98% of the new products.

For the previously labeled example 15, $z=0.7113517689259663$ gives nine uniform log-cells. If the source is unrestricted, each cell has probability $1/9$ of containing the larger factor in the continuous model. At this $z$, the maximum single-guess probability within 1% is 11.7448%. The 0.687% miss of the second entry was identified using the supplied factor.

## How success changes with precision

| Larger-factor tolerance | Learned one-guess hits on 5,000 | Best one-guess probability under the five continuous source laws |
|---|---:|---:|
| 1% | 2,154 (43.08%) | 43.8115% |
| 0.1% | 229 (4.58%) | 4.7754% |
| 0.01% | 26 (0.52%) | 0.4815% |

The learned guess was optimized separately for each tolerance. The population values integrate the optimal conditional window probability over each source's product distribution, with the true source law and group available. Sample percentages fluctuate around population values. The unrestricted one-guess probabilities at 1% are 12.5214% for the larger factor and 6.3885% for the ratio $q/p$.

There is also a small-tolerance bound. For component $j$ with weight $\pi_j$ and band $[a_j,b_j]$, the area above the full-width cutoff is $A_j=b_j-a_j-\tfrac12\log(b_j/a_j)$. In $(z,\log x)$ coordinates the joint density equals $\pi_j/A_j$ on the permitted interval. Folding about $\tfrac12\log z$ gives a step-function joint density in $(z,T)$. Let $H(z)$ be its maximum height, ignoring isolated endpoints. A window of log-width $w$ captures at most $w H(z)$ of the joint mass at $z$. As $w$ shrinks the maximum mass divided by $w$ approaches $H(z)$ wherever the conditional support has positive width. The component heights are bounded, so integration gives

$$P_{\rm best}(e)\le J\log\frac{1+e}{1-e},\qquad
\lim_{e\downarrow0}\frac{P_{\rm best}(e)}{\log((1+e)/(1-e))}=J.$$

Here $J$ is the mean of $\int H(z)\,dz$ over the five sources with their identities available, about **24.09673**. Each factor of ten tighter tolerance ultimately costs a factor of ten in one-guess success. The integral for $J$ is a finite sum because the ordering of the support endpoints changes only when $z$ passes the product of two band endpoints, including 1.

For unrestricted factors, $T$ is uniform on $[0,-\tfrac12\log z]$ conditional on $z$. For $k$ freely placed guesses put $t=2kw$ for the larger factor or $t=kw$ for the ratio. Averaging over the full-width product density proportional to $-\log z$ yields $[1-\exp(-t)-t/2]/[(1-\log2)/2]$ for $0\le t\le\log 2$, and one above this threshold.

## Exact integers and sampling assumptions

The primary frozen guess was converted to an integer by evaluating $\sqrt N\exp(t)$ with 350 decimal digits and rounding to the nearest integer. The frozen $t$ has binary64 precision. On the new draw the smallest absolute miss across 5,000 one-guess predictions was **$2.426665492\times10^{302}$**. The median absolute miss had bit length 1,018. There were zero exact matches. On the original test there were zero exact matches as well. These are measurements of this predictor. An exact integer semiprime has a unique unordered pair of prime factors, and the continuous probability calculations supply no complexity lower bound for integer factorization.

The band-learning assumption matters even with independence. Take independent $X\in[0.90,0.91]$ and $Y\in[0.70,0.71]$, each uniform on its interval. Another generator can output $(0.9X,Y/0.9)$. Its factors are still independent, every paired product is identical, and its larger factor lies in $[0.81,0.819]$ instead of $[0.90,0.91]$. These larger-factor bands have disjoint 1% hit regions. The original study specifies a full-range independent cofactor, which rules out this ambiguity. Learning a distribution through multiplication by an independent uniform variable is related to multiplicative censoring. [Vardi, *Biometrika* (1989)](https://doi.org/10.1093/biomet/76.4.751)

## Reproduction

The package includes the original 19,000-product experiment in its complete ZIP, a working copy of its frozen band fit and 4,000 historical test products, all 5,000 new products and labels, the two frozen prediction files, the numerical ceilings, and exact list certificates. The new draws use the same five conditional sampling laws as the earlier experiment and distinct reproducible random streams. The cross-archive audit verified 24,000 distinct products and 48,000 distinct probable primes across both studies. All 10,000 newly generated factors passed a second GMP probable-prime check.

Use Python 3.11 or later with NumPy and SciPy. From this directory run

```sh
python predict.py
python score.py
python theory.py
python certified_lists.py
python verify.py
```

The included results were produced with the versions in `results/versions.txt`. Prediction reads only the public products, group IDs and frozen fit. True source parameters enter the scoring, model ceilings and containment checks. The original run's input and prediction hashes are in `results/freeze.json`. The paired uncertainty uses 20,000 within-group bootstrap resamples. To check disjointness and compare against the old frozen medians, also run the following with the original experiment archive.

```sh
python audit_archive.py original/blind_ratio_experiment.zip
```

That audit reproduced the original medians to within $9.3\times10^{-13}$. The new public and labeled datasets are included directly. To regenerate them, compile and run `fresh/generate.cpp` from the `fresh` directory with GNU C++17, OpenMP, GMP and libstdc++. The generation seeds and row count are in `fresh/design.json`.

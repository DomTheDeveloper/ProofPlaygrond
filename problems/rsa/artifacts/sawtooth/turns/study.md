# Two factor paths from one product

This is a reproducible mathematical and statistical audit of binary turns for p < q and N = pq. It uses numerical bisection in factor value. Each numerical cell contains consecutive prime rows in the larger-prime ordering of OEIS A339116. Bisection by prime rank would produce different words. All public congruence claims below apply to arbitrary odd factors.

## Reproduce

Run from the extracted directory. Python 3.10 or later, NumPy and mpmath are required for the analyses. The archive includes a compact input containing the original frozen model, the exact original evaluation labels and all 24,000 prior product IDs. Either that compact archive or the earlier full `Sawtooth-branch-audit.zip` works as the first argument.

~~~sh
python conditional_turns.py inputs/cohorts.zip fresh/private/labels.tsv rerun
python phase_scores.py inputs/cohorts.zip fresh/private/labels.tsv rerun
python suffix_xor.py fresh/private/labels.tsv rerun/suffix_xor.json
python relative_bit_bias.py fresh/private/labels.tsv rerun
~~~

The confirmation cohort has 1,000 newly generated products from each of five fixed sources. One factor is drawn from the specified bands, the other independently from the full 1,024-bit range. Each prime sample uses rejection among odd numbers and 25 GMP probable-prime repetitions. A component is held fixed while rejecting products with equal factors or fewer than 2,048 bits. A separate check with 35 GMP repetitions was performed on all 10,000 new factor labels. The run used a new deterministic stream per row. The five source settings, fresh public inputs and fresh labels accompany the scripts. To regenerate the new data in a separate working directory, compile `fresh/generate.cpp` with C++17, OpenMP and GMP, create a `private` directory there and run the executable. The generation and recheck commands appear at the top of the two source files.

The four scored partitions are independent generator streams and disjoint by decimal-product SHA-256. They contain 5,000 fresh, 5,000 archived primary, 2,500 archived repeat and 2,500 archived reserved cases. The confirmation IDs were checked against all 24,000 earlier product IDs. Depth 512 is the prespecified single observation per product for fine-scale confirmation. Rows at different depths on a product are dependent. The true larger prefix is supplied as diagnostic input throughout the next-turn experiment. The two-parent control also receives the true smaller prefix. Descendant bits are read from labels for scoring. The residual-calibration test was added as an exploratory check and uses the old primary split to fit the adjustments.

## Exact suffix agreement from the public product

Number bit positions from zero at the least significant end. Use XOR, denoted by ⊕. For odd p and q,

    (p ⊕ q) mod 8 = (N − 1) mod 8.

The four odd residues modulo 8 form the Klein four group. The bits at positions 1 and 2 give its two binary coordinates in the ordinary encoding after dropping the last one. The identity also follows by checking the four-by-four multiplication table. In a 1,024-bit numerical factor path, bit 1 corresponds to turn 1,022 and bit 2 to turn 1,021. A zero XOR bit means the paths take the same turn at that position. A one means opposite turns. The least significant bit itself is one for both primes, so its XOR is zero.

For odd residues u,v with uv≡N modulo any sufficiently large power of two, ask which individual bit s of u⊕v is fixed across every compatible pair. To test bit s it suffices to work modulo 2^(s+1). Every odd u is a unit, and v=N/u is determined at that modulus. Any such pair lifts to a solution for every higher prescribed modulus by keeping an odd representative of u and using its inverse there. When the bit is fixed, its value equals bit s of N−1, by the permissible residue choice u=1. The fixed cases are as follows.

| Bit s | Condition for being fixed |
|---|---|
| 0, 1, 2 | Every odd N |
| 3 | N ≡ 3 or 5 modulo 8 |
| 4 | N ≡ 3 or 13 modulo 16 |
| Every s ≥ 5 | Both XOR values occur for every odd N among compatible residue pairs |

For s≤6 the table is checked by complete enumeration of the odd units for every odd product residue. The following proof covers every s≥7. Let L=2^(s−3) and work modulo 2^(s+1)=16L. For either b=1 or b=3, all eight values u_j=b+jL, j=0,…,7, have bit s equal to zero. Because L² is divisible by 16L, expansion of the inverse gives

    N/u_j ≡ N/b − j L N/b²  (mod 16L).

Taking the quotient by L and reducing modulo 16 gives eight consecutive terms of an arithmetic progression with odd step c=−N/b² mod 16. If bit s of every cofactor in this progression were the same, the eight quotients would occupy exactly one cyclic interval of length eight, either 0,…,7 or 8,…,15. A set of eight consecutive progression terms intersects its translate by c in seven terms. A cyclic interval of length eight in Z/16 meets its translate in seven terms only for c=±1. Thus N must be ±b² modulo 16. Taking b=1 requires N=1 or 15 modulo 16. Taking b=3 requires N=7 or 9 modulo 16. These requirements are disjoint. At least one progression therefore contains both XOR-bit values.

This classifies each individual *relative* bit for the congruence relaxation. The result leaves room for correlations across bits and for additional constraints on the ordinary integer factors. For a concrete example, 9,797=97×101 and 8,453=79×107 both equal 5 modulo 64, have 14-bit products of two 7-bit primes, and have different XOR values at bit 5.

## Public probabilities for matching deeper turns

The modular certainty cutoff still allows a statistical prediction about whether the two turns match. For bit s from the least significant end, fix M=2^(s+1) and the public odd product residue n. Under the uniform odd-residue model, the first factor u is uniform over the M/2 units and the other factor is n/u modulo M. Each individual factor's bit s is exactly fair in this model for s≥1. Their XOR can be biased.

Let f(u) equal +1 or −1 according as u lies in the lower or upper half of [0,M). Put C(n)=Σ f(u)f(n/u) over all odd u. Then the conditional chance of agreement is ½+C(n)/M. The best possible prediction given this residue achieves ½+|C(n)|/M. The program computes every C(n) for every bit 1 through 21 using an exact integer transform. The odd units modulo 2^k for k≥3 are represented as ±5^j. The program verifies that the generated positive representatives cover all residues 1 mod 4 and that the two sign classes exhaust all units. In these coordinates C is a cyclic multiplicative-group convolution. An integer number-theoretic transform modulo 998244353 recovers its signed coefficients exactly because they are below half that modulus. The results are checked by direct enumeration for all n through bit ten and a spread of n above it. The most likely agreement flag is evaluated on the new prime products with no factor prefix supplied. Ties predict agreement.

There is a uniform quantitative upper bound in this model. The normalized additive Fourier coefficients of f vanish at every even frequency, including zero. For an odd frequency j the magnitude is 2/[M|sin(πj/M)|], which is at most 1/min(j,M−j). Their sum of absolute values is at most 2[1+ln(M/2)]. Expanding C(n) in these frequencies leaves Kloosterman sums K(A,B;M)=Σ exp[2πi(Au+B/u)/M] with both coefficients odd.

For k=s+1 take t=ceil(k/2). Write u=v+2^t j. The linear inverse expansion is exact modulo M because 2^(2t) is a multiple of M. Summing first over j gives zero unless A v²≡B mod 2^(k−t). There are at most four roots for odd v modulo that power (for powers 2 or 4 the count is smaller). For powers at least eight this follows, for example, from v²=w² implying that 2-adic valuation of one of v−w and v+w is exactly one while the other is divisible by 2^(k−t−1), unless v=±w already. Counting lifts to modulus 2^t then gives |K|≤4·2^t. Hence, uniformly over every odd n,

    advantage ≤ 16 · 2^(ceil(k/2)−k) [1+ln(2^(k−1))]².

At k=512 this is below 2^(−235) for whether bit 511 agrees. This is an upper bound under a uniform distribution over odd modular pairs, given their modular product. The real experiment has primes, ordinary multiplication, size selection and a specific sampling distribution. The inequality does not bound the information in the exact integer N.

The Fourier expansion follows the discrepancy approach used for modular inverse pairs by Blomer, Risager and Shparlinski. The bound here specializes a complete sum to powers of two. [Journal of the London Mathematical Society (2025)](https://doi.org/10.1112/jlms.70291)

## Exact geometry of two parent intervals

At numerical turn d, the width of the supplied parent for the larger factor is W=2^(1024−d). Its lower endpoint is L=floor(q/W)W and midpoint is m=L+W/2. Let J=floor(p/W) be the actual smaller-factor parent index. The midpoint supplies the observable estimate J0=floor(N/(mW)). The following sign is exact.

- When J>J0, p>N/m and q<m, so the true turn is left.
- When J<J0, p<N/m and q>m, so the true turn is right.

In these cases the rectangle of the two true prefixes and the equation pq=N force one q child even when real-valued factors are allowed. The difference J≠J0 is ground truth for the diagnostic. On an interior parent, equality leaves values on both sides of the midpoint compatible with these continuous constraints. A partial interval truncated at √N can supply additional geometry.

On the ordered part q≥√N the reciprocal map x↦N/x has slope magnitude at most one. The p interval produced from one q parent has width at most W and meets at most two consecutive p parents. If the two straddle boundary B, it is attained at x*=N/B in the q parent. Since B is grid-aligned and B≤x*<L+W, B≤L. Hence

    |N/m−B| = (B/m)|x*−m| < W/2.

The two possible p-parent midpoints accordingly produce opposite product comparisons. If both true parents are supplied and q_c,p_c are their midpoints, use the sign N≥p_c q_c to predict the same next turn for p and q. When their actual bits agree the sign gives both correctly. When they disagree the sign gives exactly one correctly. Thus the number of correct bits scored across the two factors for each example is exactly one plus the indicator that their bits agree.

## The limiting accuracy has a closed form

Let P=p/S and Q=q/S be continuously distributed ordered sizes, S=2^1024 as a unit conversion. Put r=P/Q. Inside small equal square cells of width w, the fractional locations X of Q and Y of P converge to independent unit uniforms, independent of the limiting macroscopic locations. For the band laws here this follows by summing over the square cells of their piecewise continuous joint densities. Boundaries have area zero. The result also follows from high-resolution quantization of an absolutely continuous vector, applied on every fixed subrectangle.

To first order the sign of the product relative to the two midpoints is the sign of Y−½+r(X−½). The second-order term tends to zero after normalization and the zero line has area zero. Given X, the probability that the sign predicts X's half correctly is ½+r|X−½|. Integration gives ½+r/4. The chance of a correct smaller-factor turn is 1−r/4, either by integration or by the exact two-bit agreement identity. Averaging r over the continuous generator mixtures yields the predictions in `source_predictions.json`.

At the q midpoint the cofactor phase modulo a cell tends to T={Y+r(X−½)}, where braces give the fractional part. T is uniform and independent of X given r. Using the midpoint-imputed cofactor parent therefore gives limiting q-turn accuracy ½. The true cofactor parent differs from its imputation exactly when the unwrapped Y+r(X−½) crosses either cell boundary, with probability r/4. A pair of feasible cofactor cells occurs with probability r. Conditional on the observable midpoint phase, the probability of a change tends to π=max(0,½−min(T,1−T)/r). It is zero with probability 1−r, and is uniform on (0,½) on the remaining weight r. This gives limiting Brier loss r/6 for a calibrated change probability.

With the true change flag supplied, the conditional information about the next q bit is H₂(π)−½H₂(2π), where H₂ is binary entropy. Only one of the two equally likely q children can contain a change, and its rate doubles within that child. Averaging gives r/(4 ln 2) bits from the flag and r/(2 ln 2) bits of uncertainty about the flag before observing it. The exact finite-interval probability in the risk experiment uses the fraction of the larger parent on the other side of the cofactor boundary. The bound in the next section controls the tiny difference from the log-density formula in the smooth interior. The limits apply to continuous sizes. The freshly generated exact products test the predictions at an interior depth far from both ends of a 1,024-bit factor.

To compute E[r] from a single factor-size band [a,b], integrate over the accepted area A=b−a−½ ln(b/a). For designated size x, the integral of min(x,y)/max(x,y) over accepted companion sizes y is x ln(2x) when x<√½. When x≥√½ it is x/2−1/(8x³)−x ln x. The script evaluates both antiderivatives with 60-digit arithmetic, checks them by numerical quadrature and mixes the results using the published generator weights. Fresh factor labels are unnecessary for this calculation.

## How much size information survives a correct earlier prefix?

Let z=N/S² and v=q/S in the continuous model. For a band [a,b] of weight u, its joint density f(z,v) is u/(A v) for each feasible orientation. On a parent free of active support endpoints, all contributing terms therefore equal C/v for one shared constant C. For parent [l,l+2h], the conditional probability of left is exactly ln((l+h)/l)/ln((l+2h)/l). It is independent of z and of the source mixture there. The advantage over ½ is at most h/(4l). Fitted and known-source rules use this exact left decision at fine depths, irrespective of floating-point resolution.

There is also a bound on average one-turn accuracy even if the estimator receives the true prefix. For each z sum the absolute differences of the two child masses across all parents. This sum is bounded by h times the total variation of the function v↦f(z,v), extended by zero beyond its support. To see this, pair points distance h apart inside each parent and integrate the variation on the segments between paired points. Each increment of the variation measure can be counted over at most h units of length. The Bayes success advantage is half the integrated sum. A single band's density starts at its peak and decreases across its support, giving variation twice its peak joint density. A mixture obeys the corresponding weighted bound by subadditivity. With H equal to the weighted integral of the peaks, and h=2^(−d−1), this yields success ≤½+H 2^(−d−1). For each band

    H(a,b)=[max(a²−½,0)/a + 4 max(b−max(a,√½),0) + b ln(b/max(½,b²))]/A.

Binary entropy obeys 1−H₂(t) ≤ 2|t−½|. Summing the resulting geometric series bounds the cumulative deficit from one bit of uncertainty per turn, over all turns beyond D, by H 2^(−D) bits. Thus even when given the true narrow generator and the correct q prefix through turn ten, the total remaining size-model deficit is at most 0.04045 bits. This is a continuous-source theorem. The final prime turn, determined by oddness in the integer model, illustrates the difference.

## Statistical controls and sources

The carry-probability check compares a constant rate trained on archived data, a product-geometry probability, and one exploratory arithmetic adjustment. The adjustment groups by N modulo 8, parity of floor(N/m), and the Jacobi symbol of N against the odd part of m. It learns the mean residual on archived ambiguous cells using 64 observations of shrinkage toward zero. The new labels evaluate all three forecasts. Lower Brier loss is better. The interval for incremental loss uses a paired standard error with equal source weights. These three features are an empirical check, not an exhaustive search over arithmetic statistics.

- Jimenez, L. Wang and Y. Wang, *White Noise Hypothesis for Uniform Quantization Errors*, SIAM Journal on Mathematical Analysis (2007). Theorem 4.1 gives the relevant uniform phases for independent coordinate directions. [Published paper](https://doi.org/10.1137/050636929) · [Author copy](https://www.cscamm.umd.edu/programs/ocq05/wang_ocq05.pdf)
- Wu and Verdú, *Rényi Information Dimension: Fundamental Limits of Almost Lossless Analog Compression*. The dyadic-entropy viewpoint motivates measuring how much more each true supplied prefix can reveal. [Author copy](https://www.stat.yale.edu/~yw562/reprints/renyidim.pdf)
- Stănică, *Improved deterministic integer factorization by quadratic-image sieving*, November 2026 preprint. It excludes residue classes of an auxiliary search index. The individual XOR-bit classification above concerns a different observable. [Preprint](https://arxiv.org/abs/2611.06580)
- Rudich and Rousseau, *Deterministic Factoring in Time N^{o(1)}* (October 2026), and Shunia, *An Improved Subexponential Bound for Deterministic Integer Factorization* (November 2026), address exact divisor-prefix counts as the arithmetic branch test. Their claims are cited for context. [Rudich and Rousseau](https://hexagonmath.org/2610.00600v1) · [Shunia, Lemma 4](https://hexagonmath.org/pdf/2610.00711v1)

## Files

- `conditional_turns.py`, `phase_scores.py`, `suffix_xor.py` and `relative_bit_bias.py` reproduce the tables and checks. `inputs/cohorts.zip` contains the archive views they consume. `fresh/` contains the new data and generator.
- `results/turn_results.csv` gives every group, split and depth. Columns ending in “correct” are counts. `confirmation_cases.csv.gz` gives label-keyed forecasts at all fifteen depths for every new product.
- `source_predictions.json`, `ratio_predictions.csv` and `continuous_limits.json` give distribution-based predictions, empirical mean ratios and size-information bounds. `risk_results.json`, `risk_bins.csv`, `residual_fit.json` and `residual_confirmation.csv` give the supplementary change-probability analysis.
- `relative_bit_bias.csv` gives the population-optimal and fresh accuracy for each relative bit. `relative_bit_bound.json` gives distributional ceilings at greater depths.
- `identity_checks.json` and `suffix_xor.json` give the mathematical checks and counts. `analysis-plan.txt` records the initial scope. `SHA256SUMS` covers the included data, report and code.


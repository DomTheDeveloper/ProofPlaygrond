# Sawtooth paths, factor sizes and binary carries

Throughout, p < q, N = pq, and q is the larger factor. The numerical search starts at [2^1023, 2^1024). It splits a half-open interval at its integer midpoint, with “right” meaning q is at least the midpoint. Removing the known leading 1 from q's binary expansion gives the entire 1,023-turn word, including the known final odd bit. Turn d is ordinary bit 1023−d, indexed from the least significant end. These words describe the ground truth. Finding the correct turn from a public product is a separate prediction task.

## 1. Two paths between the same tooth tips

Let Pᵢ be prime number i, starting with 2. Row i of OEIS A339116 has entries PᵢPⱼ for 1 ≤ j < i, with last entry PᵢPᵢ₋₁ in OEIS A006094. In the local convention where the first entry 6 has index 1, the flattened index of PᵢPⱼ is (i−2)(i−1)/2 + j. The published OEIS index is one greater. Consecutive row tips Tᵢ₋₁ and Tᵢ have gcd Pᵢ₋₁. Two distinct entries in the same row have gcd Pᵢ. Every height difference in a single row is a multiple of Pᵢ.

Both 527 = 17 × 31 and 551 = 19 × 29 lie strictly between the tips 437 and 667. The gcd of these tips is 23. Starting with the five possible larger-prime rows 17, 19, 23, 29, 31, bisection at the middle candidate (with equality going right) compares against 23, 29 and 31 in both examples. The outcomes are RRR for 527 and RRL for 551. Both take three comparisons. With bisection in ordinary value on [16,32), the respective paths are RRRR and RRLR. Both take four comparisons. The two products have different true rows despite sharing a tip bracket and count. This is a direct counterexample to a universal divisibility claim about the ordinary comparison count. The numeric word represents successive midpoint decisions. The prime-rank word uses the sorted prime rows and depends on the candidate domain and tie convention.

## 2. Why a size estimator predicts the early turns

In the continuous size model, the density of the pair before ordering has one factor drawn in a band [a,b] and the other uniform on [1/2,1], both normalized by S = 2^1024. Condition on full product width and z = N/S². The possible larger normalized factor y lies in [√z,1], with smaller partner z/y. Within a component, the density in y is proportional to

    [1{a ≤ y ≤ b} + 1{a ≤ z/y ≤ b}] / y.

The 1/y is the change-of-variables factor from multiplication. A mixture component of weight w contributes with coefficient w/((b−a) − (1/2) log(b/a)), since the generator fixes the component while rejecting short products. Each orientation contributes on the intersection of [√z,1] with [a,b] or [z/b,z/a]. The resulting density is piecewise C/y. Mass on a segment [u,v] is C log(v/u). The supplied larger-factor parent cell is bisected and the greater-mass half is predicted. In the first turn the parent is the entire known size range, so no hidden prefix is supplied. Results at d>1 separately report accuracy with the true parent supplied and the fraction of products whose entire greedy path through d was correct. The all-correct path metric is computed through d=20.

Equivalently, q ≥ m if and only if R = q/p ≥ m²/N. A predicted conditional CDF for R therefore gives left/right probability at m, restricted to the current parent when appropriate. For a parent [l,l+W) entirely inside a single positive-density piece,

    Pr(right | N, parent, size model) = log((l+W)/(l+W/2)) / log((l+W)/l)
                                     = 1/2 − W/(8l) + O((W/l)²).

The left half has slightly greater mass. At turn 512, W=2^512 and l ≥ 2^1023, so the departure from 1/2 has order 2^-514 or smaller. Clipping a band or support boundary can give a strong preference at earlier turns. This calculation assumes smooth continuous sizes. It imposes no upper bound on information in the exact integer product. Computation used fixed-point interval endpoints with 64 fractional bits below the integer unit, log1p on clipped intervals, and the exact monotonicity rule in uncut cells. In these data no fitted boundary intersects a turn-512 parent.

The 4,000 earlier held-out rows are a separate sample. Their source labels and learned forecasts came from the original archive. The median prediction file and fitted parameter file were checked against their archived SHA-256 manifests. The program recomputes the two absolute errors independently and reports their ratio of means. The midpoint ratio in the original study was z^(-1/2). An observed 1% ratio success uses |R̂/R−1| ≤ .01. The corresponding larger-factor prediction uses |√(R̂/R)−1| ≤ .01. These criteria have different counts.

For independent unrestricted uniform normalized sizes, log R conditional on z is uniform on [0,−log z], and the density of a full-width z is proportional to −log z on [1/2,1]. A single estimate covers log-width D = log((1+e)/(1−e)) at relative tolerance e. The optimal single-guess probability averaged over z is

    ∫ min(D,−log z) dz / ∫ (−log z) dz
    = (1−exp(−D)−D/2) / ((1−log 2)/2),

where both integrals are from 1/2 to 1 and 0 ≤ D ≤ log 2. At e=.01 this is 6.38850% for the ratio. For a single larger-factor estimate use 2D, giving 12.52143%. These continuous upper bounds use size information only.

## 3. An exact 75% relationship from the product

Modulo M = 2^k, k ≥ 3, every odd residue u has a unique expression (−1)^s · 5^E with 0 ≤ E < 2^(k−2). This is the standard direct-product description of the odd units. Let L=k−2, A=E(p), B=E(q) and T=E(N). Then T = A+B modulo 2^L. Exponents from a larger k reduce consistently to every smaller k. The sign only records the residue modulo 4. In the comparison model p and q are independent uniform odd residues. This makes A and B independent uniform L-bit words, and A is uniform even after T is fixed.

For bit j≥1, set D=2^j, t=T mod D. Given T, there is no carry into bit j when A mod D ≤ t, because then the lower part of B is t−(A mod D). There are t+1 such choices among D. Otherwise adding the lower parts wraps around 2^j. Thus the XOR of the two exponent bits equals the public sum bit Tⱼ with conditional probability (t+1)/D. Choose the more likely outcome and use equality with Tⱼ for ties. Averaging max(h/D,1−h/D) over h=1,…,D gives 3/4 for every j≥1; the bit j=0 is known exactly. High-confidence subgroups can be defined entirely from T. At a deep position the ≥90% subgroup occupies essentially 20% of residues and has model mean success essentially 95%. The finite exact count is obtained from 10 max(h,D−h) ≥ 9D.

For the whole word W=A XOR B, W is uniform, and conditioning on W leaves all bits of A independent and fair. In a column where Wᵢ=1, the next carry copies the preceding carry. When Wᵢ=0, the next carry equals Aᵢ. The top carry is discarded. Given W, the public sum reveals each carry entering columns 1 through L−1. Thus H(T|W=w) is precisely Z(w), the number of zeros in the lowest L−1 bits of w. When w and T are compatible, Pr(W=w|T)=2^(−Z(w)). Since H(T)=H(W)=L and E[Z]=(L−1)/2,

    I(T; W) = (L+1)/2 bits.

At k=1024 this is 511.5 bits shared with the 1,022-bit relation. I(T;A)=I(T;B)=0 for independent uniform exponent words. Even knowing T and W preserves the simultaneous-negation symmetry on raw odd factors: (u,v) and (−u,−v) have the same product and exponent relation. For odd u, negation modulo 2^k flips every ordinary binary bit above bit 0. Thus each such bit of a labeled factor is balanced given this modular information in the uniform residue model. This symmetry does not preserve the ordered full-size prime experiment. Individual empirical control results are reported separately. Sample log probabilities in word_likelihood.csv are evaluated under the uniform-residue model and do not estimate mutual information for primes.

A further restriction follows for any binary feature f on odd residues. If f(u) XOR f(v) is always determined by uv, putting v=1 shows that f(u) XOR f(1) is a homomorphism to the two-element group. The group representation above gives exactly four homomorphisms, including the constant. Their two independent nonconstant coordinates are the sign and the parity of E, both fixed by the residue modulo 8. This applies to exact, universally valid relations of this form; the deep-coordinate predictor is probabilistic.

## 4. Why equally spaced shifts do not vote independently

At the diagnostic turn the supplied true q parent has width W and midpoint m. Put x=N/(mW). For K shifted cofactor grids in units of W, the right vote for shift j/K is 1 when the fractional part of x−j/K is at least 1/2. For even K, every phase has a partner a half-turn away, so exactly K/2 vote right including boundary cases. For odd K, there are floor(K/2) right votes plus one if the fractional part of Kx is at least 1/2. The odd majority therefore equals a single finer-grid decision. This follows directly from counting regularly spaced points in a half-open semicircle or from Hermite's floor identity. The averaged K shifted cell centers give the midpoint of the one K-fold refined cell containing x. For even K the complete ordered vote vector contains the phase bin floor(K frac x), while the majority always ties.

Write y=p/W for the true smaller factor in grid units. Hermite's identity gives

    Σⱼ [floor(y−j/K)−floor(x−j/K)] = floor(Ky)−floor(Kx).

A nonzero difference means that p and N/m lie in different refined cells. It certifies the direction because p < N/m if and only if q > m. When only the refined p-cell is supplied, its center gives a prediction on the remainder. At K=64 this oracle control receives the true 512-bit smaller-factor parent plus six more bits, along with the true 512-bit larger-factor parent. The imputed version has only the larger parent and N. Predictions and certificate counts use exact integer arithmetic.

The smooth-model columns in shifted.csv average a diagnostic probability over the observed factor ratios r=p/q. Under local linearization, the signed distance between true and midpoint-imputed smaller factors, measured in refined cell widths, has magnitude U uniform on [0,Kr/2] if the true larger factor is locally uniform in its parent. Take the alignment of the smaller factor's grid as uniform and independent of this displacement. At displacement u, the certificate probability is min(u,1); the probability of a correct center prediction is min(1/2+u,1). Integrating gives 1/2+a/4 for a=Kr≤1 and 1−1/(4a) for a≥1 (center prediction). Certification gives a/4 for a≤2 and 1−1/a for a≥2. The aggregate comparison uses ratios from held-out labels, making these smooth-model columns descriptive benchmarks. The shifted vote identities and certificate implications hold pointwise without this model.

## Sources

- OEIS A339116, the triangle of squarefree semiprimes grouped by larger factor. https://oeis.org/A339116
- OEIS A006094, products of successive primes. https://oeis.org/A006094
- Number theory lecture notes, Theorem 3.11, structure of U(2^k). https://www.fc.up.pt/pessoas/clomp/tnc2223.pdf
- Persi Diaconis and Jason Fulman, “Carries, Shuffling, and an Amazing Matrix,” American Mathematical Monthly 116 (2009). https://doi.org/10.4169/000298909X474864
- Bartosz Sobolewski and Lukas Spiegelhofer, “Decomposing the sum-of-digits correlation measure,” Journal of Number Theory 280 (2026), 702–736; preprint 2024. They decompose correlations of digit sums under fixed additions. The XOR and conditional entropy calculation here concerns two random summands conditioned on their sum. https://arxiv.org/abs/2411.07779
- Saralee Aursukaree, Tammatada Khemaratchatakumthorn and Prapanpong Pongsriiam, “Generalizations of Hermite’s Identity and Applications,” Fibonacci Quarterly 57 (2019), 126–133. https://www.mathstat.dal.ca/FQ/Papers/57-2/pongsriiam02072019.pdf

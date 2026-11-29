# How many factor-exponent relationships can one public sum predict?

## Definitions

For an odd integer u modulo 2^(L+2), write u = (−1)^s 5^E(u) in the standard unit-group coordinates, with an L-bit exponent. Put A=E(p), B=E(q), T=E(N) for N=pq, and W=A XOR B. Then A+B=T modulo 2^L. Position zero is the least significant bit. A one in W means the factor exponents differ at that position. In the experiments L=510 and the eligible positions are 128 through 509 inclusive, giving d=382. Only N enters forecasting.

The probability model takes A and B independently uniform before conditioning on T. Thus for each fixed T, A is uniform and its partner is B=T−A. Claims about the support or about a logically forced next bit are pointwise arithmetic statements. Claims about probabilities, extrema above a confidence floor, and the growth law below refer to this model. The measured hit counts refer separately to generated, ordered prime pairs.

For a threshold h>1/2 define K_h(T) as the largest cardinality of a subset S of d eligible positions for which some single assignment w has P(W restricted to S equals w | T) ≥ h. An empty set is an abstention. All distributions and optimizations condition on the full observed T. G_h(T) denotes the corresponding largest length when S must be a single contiguous interval.

## 1. A free equality and a necessary shape for every optimal set

Write Cᵢ for the carry into position i. The bit identity is Wᵢ = Tᵢ XOR Cᵢ. If Wᵢ=1, the two addend bits differ and Cᵢ₊₁=Cᵢ. Hence, at every nonterminal position,

    Wᵢ = 1  implies  Wᵢ₊₁ = 1{Tᵢ₊₁ = Tᵢ}.

A change of public bit forces an equality between the next two exponent bits. The implication holds for every pair of integers. Appending any of these forced relations to a forecast leaves its success event exactly unchanged, including on a data set where the model assumptions might fail.

If Wᵢ=0, the addend bits at i are equal and Cᵢ₊₁=Aᵢ. Given T and the entire past through Cᵢ, Aᵢ is fair. Any simultaneously specified (Wᵢ=0,Wᵢ₊₁=w) therefore has probability at most 1/2. A >1/2 forecast cannot select these two adjacent positions with that first relation.

Combining the observations yields a characterization of the shape of every maximum-cardinality set at h>1/2. At an already selected interior position i, the next position is selected if and only if the predicted Wᵢ is one. The forward implication from a one uses maximality since an unselected forced prediction could otherwise be added. Every contiguous component of a maximum set therefore consists of zero or more differences followed by an equality, except that the eligible interval can cut off the last component. Section 3 provides the exact joint probability test for shapes that satisfy this condition.

For the contiguous problem alone, any nonterminal zero has probability cost at least one half. Consider any start j with a marginal mode of confidence at least h. If it predicts Wⱼ=0, a singleton is optimal at that start. If it predicts Wⱼ=1, its optimal block runs through the end of the constant T-run at j and includes the first changed T bit when inside the eligible interval. All of these predictions cost exactly the probability of the starting mode. A longer block would contain an interior equality. This gives an exact linear scan.

## 2. A closed transition probability

For fixed T and an incoming carry Cᵢ, let x be the conditional probability that the carry is zero. A column with public digit t updates x to (x+t)/2. The reason is that the carry opposite to t persists while the carry equal to t becomes a fresh fair bit. Since A is uniform conditional on T, future input bits of A are independent of all lower input bits. Consequently the state at i screens off the past.

For j>i, g=j−i and z=floor(T/2^i) mod 2^g, iteration gives

    P(Cⱼ=0 | Cᵢ=c, T) = (z+1−c) / 2^g.

In particular P(Cⱼ=0 | T) = ((T mod 2^j)+1)/2^j from C₀=0. Write pⱼ for the larger of the two carry probabilities at j and eⱼ=1−pⱼ for its error probability. An individual relation's mode uses this same carry and has the same confidence. Any joint assignment with mass at least h>1/2 consists exclusively of marginal modes with pⱼ≥h, because an intersection has mass at most that of each component.

For two selected positions with modal carries cᵢ and cⱼ, the conditional error at j given success through i equals

    eⱼ − σᵢⱼ 2^(−(j−i)) eᵢ,

where σᵢⱼ=+1 for equal chosen carries and −1 otherwise. This follows by subtracting the unconditioned and conditioned versions of the transition. The distinction between same carries and same public digits matters. For arbitrary pairs of positions a related covariance identity is Cov(Cᵢ,Cⱼ | T)=2^(−(j−i)) Var(Cᵢ | T). The sign of the corresponding W covariance changes when the two public digits differ.

## 3. Exact instance-by-instance optimization

List the individually eligible positions in increasing order. Let V(j,k) be the maximum probability of k correct selected assignments ending at j and choosing its marginal mode. A path ending at an earlier i extends with the transition probability from cᵢ to cⱼ. That factor depends only on i, j and T. Thus the maximum at each state suffices. Scale V(j,k) by 2^j to get an integer M(j,k). Initialize M(j,1)=2^j pⱼ. Let wᵢⱼ be the integer numerator of the transition to cⱼ with denominator 2^(j−i). Then

    M(j,k) = max over i<j of M(i,k−1) · wᵢⱼ.

Each product in the maximum has denominator 2^j before scaling. Backpointers recover the chosen positions. Below-floor states may be discarded since adding another condition cannot increase joint probability. The highest feasible k is K_h(T). The implementation refines ties by highest whole probability, earliest last position and earliest predecessor recursively. The opposite-only optimization additionally filters out modes predicting equality. A separate two-state probability filter checks every returned mask with exact integers. This optimizer scans at most O(m² k) transitions for m candidate positions and maximum stored cardinality k, holding O(m k) states. The state numerators have no more than L+1 bits. The scan predicts relative coordinates of two modular residues.

## 4. A pointwise bound simple enough to analyze

Sort the marginal errors eⱼ within the eligible interval and let b_T(x) be the greatest prefix length whose sum is at most x. For every individual T and 1/2<h<1,

    b_T(1−h) ≤ K_h(T) ≤ b_T(−2 ln h).

The union bound proves the lower inequality. For the upper bound order the selected positions. The probability all succeed is the product of the initial marginal success and the conditional transition successes. Write δⱼ for their conditional errors, with δ_first=e_first. From Section 2 and gaps of at least one,

    Σ δⱼ ≥ Σ eⱼ − (1/2) Σ eⱼ over all but the last position ≥ (1/2) Σ eⱼ.

From −ln(1−δ)≥δ, a successful certificate with probability at least h has Σδⱼ≤−ln h. This bounds the sum of the marginal errors of any feasible set by −2 ln h. Sorting then gives the upper bound. These two integers bracket the exact optimum even for highly dependent positions.

## 5. A square-root law for separated positions

Fix h in (1/2,1). For d consecutive positive eligible positions with a uniform public word T of sufficient width,

    E[K_h(T)] = Θ_h(√d).

The expectation is over T. This is a growth rate for the number of simultaneous relation claims under fixed whole-set confidence. The independence and uniformity apply to the input exponent words in this theorem.

**Upper bound.** Put B=−2 ln h. At each j, the no-carry probability is uniform over {1/2^j,2/2^j,…,1}. Therefore for 0≤u<1/2,

    P(eⱼ ≤ u) = (1 + 2 floor(2^j u))/2^j ≤ 2u+2^(−j).

For any 0<τ≤1/2 and any feasible set S, the preceding pointwise budget gives

    |S| ≤ B/τ + Σ over all eligible j of max(0,1−eⱼ/τ).

Integrating the marginal tail bound on [0,τ] bounds the expected positive part by τ+2^(−j). Choosing τ=√(B/d) gives, when τ≤1/2,

    E[K_h(T)] ≤ 2√(−2d ln h) + Σ 2^(−j).

For the 382-position interval starting at 128 and h=.95 the bound is 12.521 after rounding upward. This bounds a population mean. Individual public inputs can exceed it.

**Lower bound.** Set ε=1−h and g=floor((1/2)log₂(d/(8ε))). Consider every occurrence of a one followed by g zeros inside the eligible interval that leaves a following position j available. A zero halves the no-carry probability, so the conditional probability of Cⱼ=1 is at least 1−2^−g. Forecast the corresponding Wⱼ = 1 XOR Tⱼ. Select at most k=floor(ε2^g) distinct such positions. The union bound certifies all k at confidence h.

There are d−g−1 pattern starts with a following position. The expected number of occurrences is μ=(d−g−1)/2^(g+1). Overlapping occurrences are mutually exclusive since a nonempty proper suffix of the pattern consists of zeros while its prefix starts with a one. Disjoint occurrences are independent under uniform T. Hence the variance of their number is at most μ. For all sufficiently large d, μ≥d/(4·2^g)≥2ε2^g≥2k. Chebyshev's inequality gives probability at most 4/μ of finding fewer than k. Since 2^g is of order √(d/ε), this yields order √d certified positions with probability tending to one, proving the expected lower bound. No independence between the predicted correctness events is required.

**Comparison with one contiguous block.** Let R be the longest constant run in the d public digits. For g₀=ceil(log₂(1/ε)),

    max(0,R−g₀) ≤ G_h(T) ≤ R+1.

The lower bound skips g₀ guard bits to make an opposite run sufficiently likely. The upper bound follows from the necessary first b−1 identical public digits in a b-bit above-half-probability block. For a uniform word, E[R]=log₂ d+O(1). For completeness, P(R≥r)≤2d·2^−r by a union bound, which controls the excess above floor(log₂ d). For r≤floor(log₂ d) and sufficiently large d, the count of occurrences of a one followed by r zeros has mean at least d/(4·2^r) and variance at most its mean. Thus P(R<r)≤4·2^r/d. Summing over r controls the expected deficit by an absolute constant. As a result E[G_h(T)]=log₂ d+O_h(1). Separation changes the order of growth at the same confidence.

## 6. The boundary at exact certainty

A preselected individual relation is certain at position j exactly when eⱼ=0. From the discrete marginal formula this is equivalent to T ≡ −1 mod 2^j, including the known position zero. The only certain positions are j≤v₂(T+1), clipped to the allowed word. If the first eligible position is a≥1, then even after choosing positions from the entire public sum, the probability of finding any individually certain relation under uniform T is exactly 2^−a. At a=128 this is 2^−128. This statement concerns predicting an actual value of W at a position. Conditional implications among positions, such as the free next relation, can be exact for every T.

There is a sharp finite coverage calculation near certainty. Fix a confidence floor 1−2^−g with g≥2 and a≥g. If the g public bits immediately preceding j are all zero, the no-carry probability is at most 2^−g. If they are all one, the carry probability is at most 2^−g. The exact marginal formula admits only one additional exceptional low residue, T mod 2^j = 2^j − 2^(j−g) − 1. Therefore the probability of finding any qualifying position across d consecutive positions is within Σ2^−j < 2^(1−a) of the chance of a constant run of length g in d+g−1 uniform digits, with the run chance as the lower bound. That chance is computed exactly by counting binary strings with last run lengths 1 through g−1. Extending a string by the opposite bit resets its last-run length to one; repeating the current bit increments it, discarding paths that reach g. The upper gap reported for the 382-position window is below 2^−127.

## 7. Why a reliable relation set gives little individual orientation

For each T=t and every one of the 2^L choices of A there is exactly one B=t−A. The selected mask, predicted bits, and reported confidence are functions of T, so they convey no further information about an individual exponent conditional on T. In particular, guessing k chosen bits of one individual exponent from T has success 2^−k in the uniform model.

Even suppose an independent source confirms that the whole predicted relation event E was correct. Before confirmation A was uniform on 2^L possibilities. Since E is a deterministic function of A at fixed t, after confirmation A is uniform on P(E|t)·2^L possibilities. The resulting entropy reduction on that successful outcome is −log₂ P(E|t), at most −log₂(.95)=0.07401 bits for a 95% claim. If the source reports both successes and failures, its average information at t is the binary entropy of P(E|t). This is a separate quantity.

The ordinary bits have an additional exact symmetry in the independent odd-unit model. Fix the full modular product n mod 2^(L+2). Replacing (u,v) by (−u,−v) preserves n and both base-5 exponents. For odd u the two residues u and −u have opposite values at every ordinary bit index from 1 through L+1. Consequently each such bit of a designated factor is fair even conditional on the entire relative exponent word. Actual ordered probable-prime factors of a full integer have size restrictions; the experiment tests ordinary bits of the larger factor separately.

## Related literature

- Christian Lomp, M3032, Number Theory and Cryptography, Theorem 3.11. Signed base-5 coordinates for units modulo powers of two. https://www.fc.up.pt/pessoas/clomp/tnc2223.pdf
- Persi Diaconis and Jason Fulman, “Carries, Shuffling, and an Amazing Matrix,” American Mathematical Monthly 116 (2009). Carry transitions in ordinary addition. https://doi.org/10.4169/000298909X474864
- Bartosz Sobolewski and Lukas Spiegelhofer, “Decomposing the sum-of-digits correlation measure,” Journal of Number Theory 280 (2026), 702–736. They organize correlations for fixed translations by the digit runs in the translating word. Here complementing one exponent yields B = complement(A) + (T+1) mod 2^L. The target statistic here is the largest simultaneously predictable subset. https://arxiv.org/abs/2411.07779
- L. J. Guibas and A. M. Odlyzko, “String overlaps, pattern matching, and nontransitive games,” Journal of Combinatorial Theory, Series A 30 (1981), 183–208. Overlap structure of word patterns. https://doi.org/10.1016/0097-3165(81)90005-4

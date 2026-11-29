# Carry runs in the relative bits of two exponents

Let L ≥ 1 and work modulo 2^L. Let A and B be the two exponent words, T=(A+B) mod 2^L the public sum, and W=A XOR B. Bit zero is least significant. For an odd product N=pq modulo 2^(L+2), the usual signed base-5 coordinates give E(N)=E(p)+E(q) mod 2^L. The actual choice in the experiment is L=510. A one in W means the two factor exponent bits differ. W refers to an encoding of the factor residues.

The structural statements below hold for every pair of words. Numerical conditional probabilities and averages use independent uniform A and B before conditioning on T. Conditional on each T, A remains uniform and B=T−A. This is a model for testing on probable primes drawn from five continuous-size-inspired generators. Contemporary work on digital correlations under translation provides a link: complementing A gives X=−A−1, so B=X+(T+1) and W is the bitwise complement of X XOR (X+(T+1)), all at width L. The fixed translation is precisely the kind of addition studied by Sobolewski and Spiegelhofer. The target here is an entire relation word.

## 1. A deterministic rule for runs

Write Cᵢ for the carry entering position i, with C₀=0. Binary addition gives Wᵢ=Tᵢ XOR Cᵢ. When Wᵢ=1, exactly one addend bit is 1, hence Cᵢ₊₁=Cᵢ. When Wᵢ=0 the addend bits are equal and Cᵢ₊₁=Aᵢ. In the uniform model Aᵢ is a fresh fair bit conditional on T and all preceding addend bits.

Suppose Tⱼ,…,Tⱼ₊ᵣ₋₁ have a common value v. If the two exponent bits differ at any position of this run, the carry equals 1−v and remains so for the next position. Within this run W therefore has the form 0^h 1^(r−h) when read from low positions to high ones. For r bits there are at most r+1 patterns. An all-ones W block crossing a change in T is impossible. These two statements use no sampling assumptions.

Set D=2^j, u=(T mod D)+1. The conditional probability of Cⱼ=0 is u/D. Indeed, each lower part A mod D is equally likely, and there is no carry precisely when it is at most T mod D. Let π=u/D if v=1 and π=1−u/D if v=0. Then the conditional probability that the entire r-bit W block equals all ones is exactly π, independently of r. If H counts the number of initial zeros in W, then

    P(H=0)=π,
    P(H=h)=(1−π)2^(−h) for 1 ≤ h < r,
    P(H=r)=(1−π)2^(−(r−1)).

After skipping g guard positions in the same public run, the probability that every remaining W position is one is 1−(1−π)/2^g. Five guards therefore guarantee at least 96.875% in the uniform model for every nonempty remainder. For the longest95 experiment, evaluate the exact conditional probability for each eligible start, take the entire suffix to the end of the clipped run and maximize its length. Equal lengths use higher conditional probability then lower start index. All windows are restricted to positions 128–509 inclusive. Selection is based entirely on T, so its conditional probability remains valid in the model after selection.

## 2. Why one-bit modes have independent errors before observing T

For j≥1, choose the modal value of Wⱼ as 1 when Tⱼ and Tⱼ₋₁ are equal and 0 otherwise. This is the complemented binary-reflected Gray code at the adjacent position, with one-bit ties chosen consistently. To see optimality, predict Cⱼ=0 when Tⱼ₋₁=1. In that case u/D>1/2. When Tⱼ₋₁=0, u/D≤1/2. The complementary prediction is then optimal or tied.

One step of the full adder shows that this guess at j is wrong exactly when Aⱼ₋₁=Bⱼ₋₁=Cⱼ₋₁. Conditional on all lower input bits there is exactly one such pair among the four possible new pairs. Before observing T, the error indicators at j=1,…,L−1 are therefore independent Bernoulli(1/4). Any fixed b positive positions have all their individual-mode guesses correct with probability (3/4)^b. Conditional on a particular public sum the errors can be strongly dependent. That distinction explains how selecting positions after observing T can yield very different joint success rates.

## 3. Optimal whole-word guessing and the Fibonacci sequence

Put X=−A−1, Y=B, d=T+1, so Y−X=d mod 2^L. A zero of W records a position where Y and X differ and contributes +2^i or −2^i to that difference. For any compatible W the sign assignment at differing positions below the top bit is forced by d. To see uniqueness, if two assignments first differ at i<L−1, their difference has 2-adic valuation i+1, so it cannot be zero modulo 2^L. At bit L−1 either sign contributes the same residue, and a matched pair leaves its bit free. Equivalently, addend bits at every W=0 column below the top are fixed by the next carry as reconstructed from T and W. All other A bits are free. Thus P(W=w | T)=2^(−h) for a compatible w, where h counts zeros in the lowest L−1 positions.

Let mₙ(x) be the minimum number of nonzero signed digits needed for x modulo 2^n, with digits in {−1,0,1} at positions 0…n−1. The top bit of the full relation is free of cost, so the most likely whole word at T has probability 2^(−m_{L−1}(T+1)). The recursions are

    m₀(x)=0,
    mₙ(2x)=mₙ₋₁(x),
    mₙ(2x+1)=1+min(mₙ₋₁(x),mₙ₋₁(x+1)).

By induction an even residue has cost at most the cost of either adjacent odd residue, with the difference at most one. This follows immediately by comparing mₙ(2x) and mₙ(2x+2) to the odd recurrence between them when two neighboring lower-level costs differ by at most one. At odd steps one may therefore pick the sign making the next quotient even. This is precisely the nonadjacent signed-binary expansion, truncated at n. Its remaining carry determines the top relation bit. Ties can yield several equally likely words.

For uniform x mod 2^n let Hₙ=E[2^(−mₙ(x))]. For even x halve without cost. For odd x choose ±1, charge one nonzero digit and skip the next zero position. The remaining quotient is uniform modulo 2^(n−2) separately on the two odd residue classes mod 4. Therefore H₀=1, H₁=3/4 and Hₙ=Hₙ₋₁/2+Hₙ₋₂/4. With F₀=0, F₁=1 this gives

    Hₙ = Fₙ₊₃ / 2^(n+1),
    E_T[max_w P(W=w | T)] = F_{L+2} / 2^L.

The L=510 average one-guess probability is about 1.33933438 × 10^−47, or 2^−155.7091. This is an average of the probabilities, not the probability at the median public word. In the fresh sample the median maximum probability was 2^−170. The scalar optimum concerns the relation, even when neither individual factor is specified.

## 4. The number of compatible words at an individual public product

Starting with (a,b)=(1,0), count carry patterns ending in state 0 or 1. Read the lowest L−1 bits of T from low to high. On public 0 update (a,b) to (a,a+b). On public 1 update to (a+b,b). The last sum bit determines W from the incoming carry, so a+b is the exact number of possible complete relation words. Distinct carry paths give distinct W because Cᵢ = Wᵢ XOR Tᵢ. Averaging one update over the next independent public bit multiplies the expected total by 3/2. The average support therefore equals (3/2)^(L−1).

Let n=L−1. After n updates the smaller and larger counts are bounded by Fₙ and Fₙ₊₁, respectively. The bounds start at (0,1). Each update keeps one component and adds the former two, proving the next bounds. Alternating additions to the smaller component achieves both. Hence the largest possible support is F_{L+1}.

There is also an exact index in Stern's diatomic sequence s. Read the low n bits of T in least-significant-first order, complement each bit and regard the resulting string as a most-significant-first binary integer m, retaining leading zeros while reading. Reversing the pair to (b,a) makes each update a child step from (s(i),s(i+1)). The original pair becomes (s(m+1),s(m)), so the exact count is s(2m+1) by Stern's odd-index recurrence. This identifies the input-specific sequence as OEIS A002487 and the largest support as a Fibonacci number in A000045.

## 5. Exact probability for a fixed interior block

For a block starting at j of length b, put z=floor(T/2^j) mod 2^b and α=((T mod 2^j)+1)/2^j. A low incoming carry c has weight α for c=0 and 1−α for c=1. Conditional on c and T, the local exponent words have fixed sum z−c modulo 2^b and one local word is uniform. The local first W bit determines c uniquely. Thus the best block probability is the larger of

    α · 2^(−m_{b−1}(z+1))  and  (1−α) · 2^(−m_{b−1}(z)).

Choosing the signed-digit mode for each carry gives the exact best single forecast for this block. The code compares integer numerators. For j≥1 its unconditional expected success has the closed form below. Put n=b−1, H−₁=1 and D=2^j.

    G(j,b) = Hₙ₋₁/12 + 2Hₙ/3 + 2(Hₙ₋₁−Hₙ)/(3D²).

To verify it, write U=2^(−mₙ(z+1)) and V=2^(−mₙ(z)). Their ratio is 1, 2 or 1/2 by the adjacent-cost bound. The larger value h has mean Hₙ₋₁ because an even argument realizes the larger value. The expected h on the unequal event, with zero contribution elsewhere, equals 4(Hₙ₋₁−Hₙ). For equal pairs the mean of max(αU,(1−α)V) is 3h/4. For unequal pairs the two orders occur symmetrically at each h by x↦−x−1 and mₙ(x)=mₙ(−x). With α continuous the mean is 7h/12. With α uniform on {1/D,…,1}, pairing the two orders gives a trapezoid sum; the single corner at 1/3 or 2/3 adds h/(6D²). Substitution gives G. For b=1 the difference term vanishes; for j=0 the unconditional optimum is Hₙ. Tests verify the complete formula including the finite-grid term.

## 6. Combining more than one public run

Within a constant run choose a suffix and predict W=1 throughout. Its failure event is exactly the failure at the earliest selected position. The failure probability doubles each time the suffix is extended downward by one position. If the failure cost of its final single position is f, the successive incremental costs are f, f, 2f, 4f, … . For a family of runs, the sum of the run failure costs bounds the probability of any error, regardless of dependence. Taking the cheapest available increments across runs until the total reaches 5% maximizes the number of selected bits under this particular union-bound certificate. To prove it, order costs nondecreasingly within each run, using the last position first in a tie. The global sorted prefix respects the within-run order. Every equal-size selection costs at least the sum of the globally cheapest increments. Taking scattered positions within a run confers no benefit over its whole suffix from the first selected position.

The actual conditional probability of all selected predictions can be calculated exactly. Initialize unnormalized carry masses (u,v)=(1,0). Before updating column i, if it is selected, keep only the carry 1−Tᵢ. At a public zero update (u,v) to (u,u+2v). At a public one update to (2u+v,v). After all L steps the exact probability is (u+v)/2^L. The extra analysis selected sets and froze their forecasts from public inputs before scoring the sets. It was added after the primary contiguous-block test.

## Individual-factor comparison

Given a fixed T, all 2^L possibilities for A have exactly one partner B=T−A. The same applies in reverse. Consequently any b bits of a designated individual exponent at positions selected from T are uniform, with exact probability 2^−b of matching any specified block. The statement is about uniform residues and the public exponent. The ordered-prime study measures the individual exponent of the larger factor as well as ordinary binary bits j+2 of that factor as controls. Relative patterns alone do not select the larger factor's sawtooth turns.

## References

- Christian Lomp, M3032 – Number Theory and Cryptography, course notes, Theorem 3.11 on the units modulo powers of two. The theorem is used for the signed base-5 coordinates. https://www.fc.up.pt/pessoas/clomp/tnc2223.pdf
- Bartosz Sobolewski and Lukas Spiegelhofer, “Decomposing the sum-of-digits correlation measure,” Journal of Number Theory 280 (2026), 702–736. Their fixed-translation digit sums supply context for the transformation Y=X+(T+1). https://arxiv.org/abs/2411.07779
- Peter J. Grabner and Clemens Heuberger, “On the Number of Optimal Base 2 Representations of Integers,” Designs, Codes and Cryptography 40 (2006), 25–39. Minimal-weight signed-digit expansions. https://www.math.tugraz.at/~grabner/Publications/countminimal.pdf
- Jennifer Lansing, “Largest Values for the Stern Sequence,” Journal of Integer Sequences 17 (2014), Article 14.7.5. Stern's recursion and its Fibonacci row extrema. https://cs.uwaterloo.ca/journals/JIS/VOL17/Lansing/lansing2.pdf
- OEIS A000045 (Fibonacci), A002487 (Stern), and A003188 (binary reflected Gray code). https://oeis.org/A000045 · https://oeis.org/A002487 · https://oeis.org/A003188

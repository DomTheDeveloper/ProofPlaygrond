# Signed Dirichlet L-functions and sawtooth binary search

Computational number theory · November 28, 2026

We tested whether a value computed from a balanced product of two primes can tell which half of its feasible prime row contains the larger factor. A real Dirichlet L-function can mark one of the two factors exactly. The calculations below measure which part of that information can actually be read from the product. The accompanying report illustrates the results.

## The row and the direction

Write N = pq with distinct odd primes p > q. In OEIS A339116 a row contains the products with a fixed larger prime p. For example, 26 lies between the increasing tip heights 15 and 35, but its row is 13, whose tip is 143. The first tip above N bounds the earliest possible row. Rows can overlap in height. [OEIS A339116](https://oeis.org/A339116)

In the experiments the factors have k bits, the product has 2k bits, and U = 2^k − 1. We search integer coordinates from floor(sqrt(N)) + 1 to U. At t in that interval, the sign of p + q − t − N/t is the sign of p − t, since the former equals (p − t)(1 − q/t). All interval endpoints and midpoint decisions in the recorded direct example use this convention. Equal-count searches over prime indices would use different midpoints.

## Individual zeta-coefficient bound

For squarefree N = pq, the coefficient of N^−s in ζ″(s)/ζ(s) is Λ₂(N) = 2 ln(p) ln(q). This follows by multiplying the Dirichlet series for ζ″ and 1/ζ and taking the coefficient at pq. The identity (ln N)² − 2Λ₂(N) = ln²(p/q) and p ≤ U yield the public enclosure

    ((ln N)² − ln²(U²/N))/2 ≤ Λ₂(N) ≤ (ln N)²/2.

At a candidate t above sqrt(N), p > t exactly when Λ₂(N) < 2 ln(t) ln(N/t). Thus success requires the whole enclosure to fall on one side of a specific threshold. The radius target of 2^−14 comes from the earlier first-harmonic study.

Case holdout-01913 has N/2²⁰⁴⁸ ≈ 0.98745621. Its 85-digit calculation from N gives midpoint 1,007,565.0797306712, radius 0.000039835830. The post-trial coefficient is 1,007,565.0797272262. The first threshold, 1,007,565.0797505262, is inside the interval [1,007,565.0796908353, 1,007,565.0797705071], whose displayed endpoints are rounded outward. One of the original 4,096 cases and zero of the 512 new cases passed the tolerance. Balance and proximity of the public product to its largest allowed value cause this success.

## One precision bit at the center

Let χ₄ be +1 at 1 mod 4, −1 at 3 mod 4 and zero on evens. Put ψ_N(a) = χ₄(a) when gcd(a,N) = 1 and zero otherwise. Write ε_v = χ₄(v), η = χ₄(N), B = L(1/2,χ₄), and A = B(1 + η/sqrt(N)). The imprimitive Euler product gives

    A − L(1/2,ψ_N) = B ( ε_p/sqrt(p) + ε_q/sqrt(q) ).

An interval computation with Euler's alternating-series transformation certifies 0.66769 < B < 0.66770. With k = 1024, each inverse square root is between 2^−512 and sqrt(2)·2^−512. Thus the public A is within 2^−511 of the actual value for every such product. If η = −1, its error is below B(sqrt(2)−1)·2^−512 < 2^−513.

If η = +1, the two signs agree. The magnitude of A−L exceeds 2B·2^−512 > 2^−512. Every approximation to L of absolute error at most 2^−512 therefore reveals the common sign. By the Chinese remainder theorem and the criterion for −1 modulo an odd prime, positive means that −1 is a quadratic residue modulo N. Negative means that both primes are 3 mod 4. Conversely, given that bit, the remaining magnitude is

    2 B N^(−1/4) cosh(ln(p/q)/4).

Approximate the hyperbolic cosine by the midpoint between 1 and cosh(ln(2)/4). Since N ≥ 2²⁰⁴⁷ and p/q < 2, the resulting error is less than B·2^(1/4)·[cosh(ln(2)/4)−1]·2^−512 < 2^−518. Consequently on this class, a guaranteed L-value approximation at any of the indicated tolerances 2^−512 through 2^−518 can be exchanged with the single decision about −1. This bit identifies a residue class shared by the primes. The original factor-row direction depends on their relative magnitudes.

For sharper bounds from each N, let H = B sqrt(U/N) and J = B/sqrt(U). The possible absolute deviation is in [2BN^(−1/4), H+J] for equal residues, and [0, H−J] for opposite residues. The former gives two possible intervals for the true L-value. All directed bounds were independently checked against the known factors at 800-bit fixed-point precision. Among 4,096 earlier products, 2,033 had equal residues, and 2,063 had opposite residues. The separate 512 had 247 equal and 265 opposite. For all 2,280 equal-residue cases each of the two candidate intervals had radius below 2^−518. On the first cohort the signed deviation, measured in units of 2^−512, had magnitude 1.341–1.608 for equal residues and at most 0.273 for mixed residues. The plotted signs use the known factors after the public computations.

## Tagging one factor with a character chosen from N

For a negative fundamental discriminant D write χ_D(a) = (D/a), the Kronecker symbol. Choose D with Jacobi symbol (D/N) = −1. Such a character takes +1 at one prime r and −1 at the other u. For N = 3 mod 4, D = −4 suffices. When N = 1 mod 4 test D = −8, then D = −ℓ or −4ℓ according as the odd prime ℓ is 3 or 1 mod 4. In the latter search (D/N) = (ℓ/N). In the former even case (−8/N) = (2/N). The Jacobi character modulo the squarefree product is nonprincipal. Applying Lamzouri–Li–Soundararajan, Theorem 1.1(2), to its kernel gives ℓ ≤ (ln N)² under Dirichlet GRH, since neither factor is that small in these inputs. Sutherland's November verification covers the Dirichlet GRH statements used here. All 4,608 actual choices were verified directly by the Jacobi symbol. The maximum |D| was 116 in the original set and 52 in the new set. [Least quadratic nonresidue and related bounds](https://www.math.ksu.edu/about/personal/xiannan/papers/QuaResL1ver2Sound.pdf) · [MIT verification](https://math.mit.edu/~drew/grh/)

Put ψ(a) = χ_D(a)·1_{gcd(a,N)=1}, and c_D = L(0,χ_D) = −Σ_{a=1}^{|D|} aχ_D(a)/|D|. The imprimitive Euler relation gives L(s,ψ) = L(s,χ_D)(1−r^−s)(1+u^−s). Taking the derivative at zero gives the exact identity

    L′(0,ψ) = 2 c_D ln(r).

All c_D are positive, and the imaginary quadratic class number formula gives c_D = 2h(D)/w_D ≥ 1/3. Example: for N = 143, D = −4, the derivative is ln(13). An independent finite-period log-gamma calculation measured this slope. In general r may be either factor. At cutoff t > sqrt(N), the larger prime lies to the left exactly when N/t < r < t. Equality at either endpoint identifies the cutoff as the larger factor.

The real-value geometry can also be written with F(s) = L(s,ψ)/L(s,χ_D):

    N^(s/2) [F(s) − 1 + N^−s] / 2 = sinh((s/2) ln(r/u)).

The slope distinguishes which tagged factor is larger when the signed quantity is measured. The square ln²(p/q) in the ordinary-zeta coefficient loses orientation at the diagonal.

Omitting h additional known primes with χ_D(ℓ) = −1 multiplies the slope by 2^h. A nearest-integer value of that amplified slope localizes ln(r) to error at most 1/(2^(h+2)c_D). At h = 1,026 this puts r within half an integer throughout the 1024-bit-factor range. The amplified slope at this precision was generated from the answer key in both large cohorts.

| Additional known primes h | First decisions from calibrated derivatives, original 4,096 | First decisions from calibrated derivatives, new 512 |
| --- | ---: | ---: |
| 0 | 250 | 28 |
| 4 | 2,836 | 347 |
| 8 | 4,004 | 495 |
| 12 | 4,092 | 509 |
| 14 | 4,095 | 512 |
| 16 | 4,096 | 512 |

Every classified branch was checked. At different gains the rounded bins have different endpoints, so the results for one product need not be nested. Calculating only from N and the size promise certified the unamplified rounded slope on 1,008 + 134 products, and certified nine rounded slopes at gain 16 (h = 4). All the public slope certificates straddled the midpoint decision boundary or otherwise permitted both answers. Their sign alone gave zero certain first directions.

## One positive value and power sums

Put d = 2^j and s = 1/d. Let F = L(s,ψ_N)/L(s,χ₄). Set z = N^s(1−F)+η and w = ηN^s. These are the sum and product of a = ε_q p^s and b = ε_p q^s. The map (z,w) ↦ (z²−2w,w²) replaces a,b by a²,b². For j ≥ 1 its jth iterate therefore gives p+q in its first coordinate. This directly yields the sign of the row at any cutoff.

One way to specify sufficient absolute precision is to omit the known primes ℓ = 3 mod 4 in a squarefree R coprime to N. This multiplies the real value by G = ∏(1+ℓ^−s). A nearest-integer reading of the enlarged L-function (level 4NR) gives F to absolute error below 1/G, because β(s) = L(s,χ₄) > 1/2 for positive s by its positive integral. A deterministic sufficient bound is

    G ≥ 4d² · 2^(k + ceil(k/d)).

For a proof, fix w and take the absolute value of the possible z to resolve the redundant sign branches. Projection onto the feasible interval of |z| cannot enlarge the measurement error. The derivative of a^d+b^d with respect to z at fixed w is d(a^d−b^d)/(a−b), with its limiting value used at a=b. Its magnitude on the feasible branch is at most d²(2^(k/d))^(d−1). Multiplying this by the error N^(1/d)/G in z gives at most 1/4 in the sum, enough for nearest-integer recovery. The actual decoder used outward-rounded rational intervals and checked both the integral discriminant and the exact product.

At d = 1,024 the bound is 2^1047. The first 1,054 primes 3 mod 4, ending at 18,191, give a rigorously lower-bounded log₂ gain above 1047.585. Their product takes 13,166 bits. The input to an L-value evaluation then has level of 15,215 or 15,216 bits. On the first 4,096 answer-key readings the largest certified sum-interval width was below 0.330284. On the new 512 it was under 0.326878. All 4,608 returned the known factors. The same calculation with d = 2 requires gain 2^1540 under this sufficient bound. A separate sieve certified this gain with 9,222,295 primes through 342,931,747 and an estimated padding length of 247,364,629 bits. The rounded observable itself contains many significant bits. These size calculations measure the precision that a fast evaluator would have to supply.

## Direct numerical evaluation and cost

Thirty-one new 12–88-bit products were generated from fixed SHAKE labels. All 57 distinct factors across them were proved prime by trial division. Thirty-three cases including two earlier examples returned correct factors at both s = 1/2 and s = 1/1024. A separate gamma-sum test on 18 cases through 24 bits read the derivative directly from the character's full period. On 20 products we rounded the genuinely computed positive L-value after amplification, decoded its factor sum, then verified that integer rounding independently with exact dyadic enclosures and the recovered factors. The 20 are included in the 33.

For the derivative, the Hurwitz zeta decomposition and ζ′(0,a) = ln Γ(a) − ln(2π)/2 give L′(0,ψ) = Σ_{a=1}^{M} ψ(a) ln Γ(a/M), where M = |D|N. The other terms vanish by L(0,ψ)=0 and the zero character sum. This scan uses the public ability to test whether an integer is coprime to N.

For the two positive real values we split an odd theta series and its Fourier transform at the same scale. The primitive character is χ₄. The induced period is 4N. The Fourier coefficients involve the Ramanujan sum c_N(m) times χ₄(m). For m<N, the indicators of positions e with gcd(e,N)>1 determine 1−c_N(m) by convolution with h(j)=∏_{ℓ|j}(1−ℓ). Indeed c_N(m)=Σ_{d|gcd(m,N)}d μ(N/d). For m<N at most one of p,q divides m, so 1−c_N(m) is p or q when that prime divides m and is zero otherwise. If p|m and q∤m, the convolution Σ_{e|m}e·1_{gcd(e,N)>1}h(m/e) reduces to p times (id*h)(m/p) = p because id*h is the constant-one function. Here id(n)=n. The code substitutes this into the complementary incomplete-gamma sum. The Gaussian weight decays as exp(−πm²/(4N)). The records give the finite cutoff for each product. Direct values used multiprecision numerical arithmetic, with exact multiplication checks on all recovered factors. The raw reported digits are numerical approximations. [Ramanujan sums](https://dlmf.nist.gov/27.10) · [Computing special values of motivic L-functions](https://arxiv.org/abs/math/0207280)

The largest direct case was 226921472614710861155239381 = 16674300771781 × 13609054779601. Its interval-product filter found a bracket of 3,677,618,176 candidate positions, then 32,768 on a second pass. It tested 132,396 candidate nonunit indicators and found nine up to 128,148,200,680,702. The full-grid allocation was too large at 80 bits and above, which prompted this restricted-window implementation. The 88-bit run took 66.76 seconds, of which 66.73 seconds found the indicator positions. Those positions already convey divisor information. On a 72-bit input the previous full interval method took 3.61 seconds, a full-grid theta calculation 7.01 seconds, and the windowed theta calculation 1.39 seconds. These are single-run observations on the same machine. This experiment supplies no improved asymptotic bound over the underlying interval method. [Block-product methods](https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf)

The 88-bit example's cuts, reconstructed from the measured sum 30,283,355,551,382, begin at 16,328,049,484,753 (right), 16,960,117,764,584 (left), 16,644,083,624,668 (right), and 16,802,100,694,626 (left). The 41st cut is equality. One direct evaluation provided the sum used for all 41 comparisons.

## Literature closest to the branch question

The archive incorporates the [35-paper sawtooth survey](bibliography/previous-bibliography.md), [follow-up literature table](bibliography/literature.md), and [reading guide](bibliography/reading-guide.md) from the preceding experiments. These lists overlap. Below are direct precedents and papers bearing on the particular evaluations in this note.

- **Factor-ratio bisection.** Sam Blake classifies which side of a candidate ratio p/q lies on. Its probabilistic classifier supplies a proposed decision. The paper describes how prediction errors limit the search. Shamir's earlier factorial test gives an exact threshold in an arithmetic model with unrestricted intermediate integer sizes. [Blake](https://arxiv.org/abs/2308.12290) · [Shamir](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TM-091.pdf)
- **Many characters and hidden residue signs.** Hiary amortizes the cost across quadratic characters whose conductors fill a dyadic interval. Here one prescribed imprimitive character is attached to one N. Corrigan-Gibbs and Wu study Legendre signatures under quadratic-residuosity assumptions, and distinguish versions of the decision problem. Our equivalence concerns the single fixed integer −1 when N is 1 mod 4. [Hiary](https://arxiv.org/abs/1608.06614) · [Corrigan-Gibbs and Wu](https://opencryptology.org/2024/1252/versions/20260428T172000Z.pdf)

- **Exact binary-prefix decision.** Joseph Shunia's November 2 preprint counts divisors satisfying a prescribed binary prefix and extracts a factor one bit at a time. A positive count for the proposed prefix is precisely a direction indicator in binary-prefix coordinates. The claimed deterministic cost is 2^{O(n/sqrt(log n))} for n input bits. This is a preprint claim. Its evaluation cost is central to the comparison. [Shunia](https://hexagonmath.org/2610.00711v1)
- **Multilevel descent.** The November 26 SJTU-hosted preprint claims expected L_N[1/3,2.97] bit operations under Dirichlet GRH. It analyzes relations among varying number fields. Its theorem gives a separate algorithm and does not bound the cost of the particular imprimitive L-value here. [Preprint](https://crypto.sjtu.edu.cn/factoring.pdf)
- **Computing L-values.** Johansson's high-precision complexity estimate treats the character modulus as fixed. In these inputs the imprimitive level grows with N. Dokchitser explains incomplete-gamma expansions starting from a functional equation. Kedlaya and the NIST DLMF give the Euler factors and character/Hurwitz relations used in the algebra above. [Johansson](https://arxiv.org/abs/2110.10583) · [Dokchitser](https://arxiv.org/abs/math/0207280) · [Kedlaya](https://kskedlaya.org/ant/chap-lfunc.html) · [DLMF §25.15](https://dlmf.nist.gov/25.15) · [DLMF §25.11](https://dlmf.nist.gov/25.11)
- **Other deterministic approaches.** Harvey and Hittmeir's 2026 paper improves the construction of elements of large multiplicative order, a component of several deterministic factoring algorithms. Gao, Feng, Hu and Pan treat balanced semiprimes with a different combination of small-root and group methods. Both are relevant benchmarks for a proposed improvement. [Harvey–Hittmeir](https://arxiv.org/abs/2601.11131) · [Gao et al.](https://eprint.iacr.org/2025/1004)
- **Zero locations.** The MIT verification records a zero-free half plane and a critical-line theorem for all Dirichlet characters in their stated domains. They support the least-witness application above. The finite Euler-factor identities and the central precision-band theorem follow without an assumption about zeros. [Statements and checks](https://math.mit.edu/~drew/grh/) · [Lamzouri, Li and Soundararajan](https://www.math.ksu.edu/about/personal/xiannan/papers/QuaResL1ver2Sound.pdf)

## Reproducing the results

Use Python 3.11+ with SymPy, NumPy, SciPy, and mpmath. For the toy numeric experiments and the new large data generator, install a C++17 compiler plus GMP and GMP's C++ headers. The PDF renderer also uses Matplotlib and ReportLab. The archive contains only generated numerical case files, source, results, and the report. The large products are deterministic next-probable-prime samples conditioned on occupying 2048 bits, with distinct 1024-bit factors. In particular the sampling is gap-weighted. The records for the 4,096 original products come from the preceding First-Harmonic-Blind-Results study. Its factor candidates and those of the new 512 have no duplicates across the two cohorts. The earlier study separately verified primality for both factors of the coefficient-certified case using explicit GRH witness bounds. In the new cohort primality evidence consists of the GMP probable-prime screen.

Run the product-only stages before opening the answer files. Run the calibration and scoring stages separately.

    python generate_small.py
    python new_holdout.py
    python public_twists.py
    python public_twists.py confirm
    python public_coefficient.py
    python public_coefficient.py confirm
    python central_windows.py
    python central_windows.py confirm
    python public_rounding.py
    python public_rounding.py confirm
    python real_trials.py gamma
    python real_trials.py theta
    python real_trials.py grid
    python real_trials.py window

    python reference_readings.py
    python reference_readings.py confirm
    python audit_readings.py
    python audit_readings.py confirm
    python precision_band.py
    python check_experiments.py
    python validate_full.py

To regenerate the original 4,096 product and answer records from their labels, run python generate_original_cohort.py data. The optional earlier-method timing command is python baseline_benchmark.py PATH/First-Harmonic-Blind-Results.zip. The optional large fixed-half padding sieve can be built with g++ -O3 -std=c++17 central_padding.cpp -lgmpxx -lgmp -o central_padding and run with ./central_padding. To rebuild the PDF, use python make_report.py OUTPUT.pdf.

The public algorithms read only product files and public intermediate records. The files named calibrated-readings are synthesized using the answer keys. The files named calibration-audit and calibration-directions describe the information in those supplied readings. The files named theta-blind, grid-blind, window-blind and gamma-blind record evaluations that did start with N alone. The both-cohort-verification file records independent window checks for all 4,608 large cases and the complete 88-bit midpoint replay.

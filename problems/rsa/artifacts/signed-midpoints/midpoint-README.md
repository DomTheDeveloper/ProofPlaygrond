# A midpoint test on RSA-2048

28 November 2026 · Computational number theory

The published challenge number is in rsa2048.txt. Two independent congruence calculations excluded 285,301,112,939 consecutive integer positions around a specified midpoint of its larger-prime axis. The answer can still be on either side. The separate test on eight specially constructed 2048-bit products recovered all eight factor pairs from an opaque list of products. The same two windows on 4,608 ordinary generated products recovered zero pairs. The complete positive results are in Eight-2048-bit-Factorizations.txt.

## What each test knows

- The challenge computations use only the published integer. The full-width comparison sample consists of 4,096 previous products and a separate 512-product set from the preceding signed-L-function study. The generators round deterministic SHAKE-derived seeds upwards to the next GMP probable prime and require two distinct 1024-bit factors and a 2048-bit product. This produces a gap-weighted sample. The input products and the disclosed candidate primes are separate files. The 9,216 candidate primes are distinct.
- Eight additional products were designed as positive controls. Five have their larger prime close to the original arithmetic midpoint. Three have it close to the geometric midpoint. All eight control products are distinct. The solver reads eight-products-only.json, whose keys are truncated hashes of the decimal integers. It uses the same two windows for every input. The supplied factors enter only the subsequent scoring. The five sensitivity pairs in the separate bit-flip experiment are additional constructed examples. FLINT's deterministic primality predicate proved the 36 distinct primes across these constructions.
- In the 2048-bit L-function calibration, the factor pair supplies the rounded derivative or coefficient. The subsequent decoder only uses N and the supplied readings. In the small direct L-function experiments, all values were actually evaluated with rigorous real intervals using N and the specified character. Keep these two data sources separate.

## Two coordinate systems

Write N=pq with p>q odd primes. Set R=floor(sqrt(N)), U=2^1024−1, and H=(p+q)/2. The ordinary search for p runs from R+1 to U under the equal-factor-width promise. It takes t=floor((R+1+U)/2) for its first cut. The increasing coordinate

    h(x) = (x + N/x)/2         for x ≥ sqrt(N)

satisfies h(p)=H, an integer, and H²−N is a square. At t, the sign of H−h(t) is the sign of p−t. Square-residue checks can rule out a proposed H without knowledge of either factor. The coordinate identity underlies Fermat's method. [Erra and Grenier](https://eprint.iacr.org/2009/318)

For a log-distance bisection on d=p−R in [1,D] with D=U−R, the first cut is g=R+floor(sqrt(D)). The identity h(g)−sqrt(N)=(g−sqrt(N))²/(2g) bounds this increase by D/(2g)<1 on the stated 2048-bit domain. Thus the interval [ceil(sqrt(N)),floor(h(g))] contains at most one integer. If there is none, the answer is right. Otherwise test its square condition and compare the resulting larger root with g.

All 4,608 ordinary inputs gave right. The integer interval was empty in 4,047 cases. Modulo 64, 27, or an odd prime at most 19 sufficed for the other 561. The second geometric cut after a right decision is R+floor(sqrt((floor(sqrt(D))+1)D)). For the ordinary data the base-two logarithm of the number of newly included possible half-sums ranged from 500.04 to 508.84, with median 507.89. For RSA-2048 it was 506.54. A first log bisection removes about half the logarithmic distance range while preserving almost all integer positions on the original prime axis.

## Certified midpoint margins

For the ordinary sample let K=2^20 and F=floor(h(t)). We covered the consecutive integers from F−K/2+1 to F+K/2. If all fail a local square test, then H≤F−K/2 or H≥F+K/2+1. Invert H↦H+sqrt(H²−N), rounding outwards to the possible integer p on each side. The resulting minimum distances |p−t| ranged from 3,343,370 to 166,398,972. The median was 4,883,111.5. The two tested windows were the arithmetic window just described and the K consecutive half-sums starting at R+1. Across 4,608 products each window covers 4,831,838,208 positions in aggregate. All were excluded. The bound on distance is useful even when the sign remains undetermined.

For the actual RSA-2048 challenge we covered K=2^34 half-sums at each location. Modulo 64 and 27 and the odd primes through 127 sufficed at the arithmetic midpoint, and primes through 113 sufficed near the diagonal. The challenge's larger factor is at least 142,650,556,465 integer positions from t. Its offset above R exceeds 2^529.41 to the displayed precision (log₂ of the certified lower endpoint offset is 529.41022398). The excluded midpoint interval occupies approximately 2^−982.85 of [R+1,U]. An independent CRT construction and Euler-criterion sieve reproduced both empty intervals. Exact integer endpoints are in results/rsa2048-bounds.json. These exclusions hold for any odd prime factorization of this number that has p>q. The interpretation of U as a universal upper endpoint uses the equal-width promise.

The eight designed cases yielded exactly one locally admissible position in exactly one window apiece. Every surviving half-sum produced a square over the integers and verified by direct multiplication. The five ordinary-midpoint offsets were −1, 0, +1, −1,042,411 and +556,633. Their factors are widely separated, with p−q>2^1000. Construction deliberately linked p to the public midpoint. Solving them therefore supplies an arithmetic test and a positive control, without providing a success rate for independent products.

## What all powers of small primes leave unresolved

Use the exact integer sum S=2H and the local polynomial X²−SX+N. For each odd prime l≥5 coprime to N, at least c_l=(l−2−(N/l))/2 residue classes of S modulo l give two distinct roots. Here (N/l) is the Legendre symbol. Indeed the units a pair off as a and N/a, except at the 1+(N/l) fixed points. Removing those fixed points and dividing by two gives c_l. Every simple root lifts to all powers of l.

At 2 and 3 use the moduli 128 and 27. For each unit a enumerate S=a+N/a modulo this modulus and retain classes with e>2v_l(2a−S), where e=7 or 3. For every integer S in such a class, the strong form of Hensel's lemma gives a root at every power. At 2 there are at least two retained classes, at 3 at least two. The number of CRT classes in one combined period M=128·27·∏l is the product of these local counts, where the product of odd primes starts at 5. An interval of W consecutive integer sums contains at least floor(W/M) complete periods. This bound counts actual integers S rather than assigning a probability of survival.

Applied to every half of every ordinary arithmetic cut with l≤719, this proves **more than 2^869 admissible integer sums per side**. For the published challenge the respective lower bounds have log₂ values 881.19 and 882.66. These sums fit the real factor-size interval and yield roots at every power of all tested primes. At most one of these sums is the actual factor sum in that interval. These counts describe the power of this particular local test. The global square condition still distinguishes the true sum. For the segment between the first and second geometric cuts, primes through 359 leave at least 2^419 sums on every ordinary input. The audit independently checks an explicit representative in each interval via p-adic square criteria. [Bower, Evans, Luo and Miller](https://arxiv.org/abs/1212.2930) · [Hensel's lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf)

For reference, the limiting fractions of admissible sums in the l-adic integers for odd l are (l−1)/(2l) when N is a nonsquare and (l−3)/(2l)+1/[l(l+1)] when N is a square. In the square case the two singular classes each contribute 1/[2l(l+1)] by summing the even positive valuations of S−2sqrt(N) or S+2sqrt(N). For l=2 the limiting fractions are 1/8 for N=3 mod 4, 1/16 for N=5 mod 8, and 1/48 for N=1 mod 8. In the last case write S=2m and fix a 2-adic odd square root u of N. Near either ±u write m=±u+2^j t with t odd. Only odd j≥3 work. One t class mod 8 works for each such j and sign. The exact finite-power sumset literature supplies the corresponding finite counts. The included program independently enumerates 58 finite images. The interval lower bounds above use only the explicit lifting classes.

## A joint direction from rounded derivatives

Take a negative fundamental discriminant D with χ_D(N)=−1. One factor r has χ_D(r)=+1. Omitting the Euler factors at p and q gives ψ_D and L′(0,ψ_D)=m_D ln(r), with m_D=2L(0,χ_D)>0. The earlier work supplied this identity. This study tests whether several nearest-integer observations y_D can decide a midpoint that each observation leaves open. [Dirichlet L-functions](https://dlmf.nist.gov/25.15) · [Quadratic characters](https://math.stanford.edu/~conrad/248APage/handouts/quadchar.pdf)

Write x=ln(p/sqrt(N)), c=ln(N)/2 and b_D=y_D−m_D c. The inequality |m_D x−b_D|≤1/2 allows χ_D(p)=+1. The mirrored inequality |−m_D x−b_D|≤1/2 allows −1. Folding each interval onto the nonnegative x-axis gives a single interval. If each such interval contains the midpoint value x_t=ln(t/sqrt(N)), their intersection contains it as well.

Extra information comes from the signs themselves. When just one sign is possible at x_t, the other sign is farther from b_D and remains impossible for every x≥x_t. Thus a claim that p≥t must satisfy all the forced signs. Encoding the squareclass of D by its parity vector on −1 and the rational primes gives a linear system over F₂. A dependency with a square product of discriminants and an odd number of required negative signs is impossible. This rules out the entire right half and proves p<t.

For N=2279 and t=55 the directly computed nearest integers were 8, 16, 15 and 16 for D=−8, −15, −20 and −24. Each reading alone allowed the cutoff. At or above it the signs would have to be +,+,−,+. The four discriminants multiply to 240². Their signs must multiply to +1. The certified answer is left, and 2279=53×43. For the complete set of 14 full-width products of distinct six-bit primes, single readings in the family |D|≤32 resolved one and the joint test resolved two. Three additional examples were selected after calibration and directly verified. In total 101 real derivatives were independently rounded using Arb interval arithmetic.

Direct computation uses the finite Hurwitz decomposition and ζ′(0,a)=lnΓ(a)−ln(2π)/2. With M=|D|N, the simple zero removes the scale term, leaving Σ ψ_D(a) lnΓ(a/M). Gauss multiplication groups the primitive part into |D| terms plus L(0,χ_D) ln N. The remaining terms occur at positions sharing a factor with N, found from public gcd tests. Enumerating those gcds already exposes factors on these small inputs, so this calculation tests the identity and its signs. For N=2279 all four decisive observations were also checked against the full, uncompressed period sum. [Hurwitz zeta derivative](https://dlmf.nist.gov/25.11.E18) · [Gauss multiplication](https://dlmf.nist.gov/5.5.E6)

At 2048 bits, when every rounded derivative is computed from the known factors for calibration, using the whole family |D|≤64 adds 62 correct decisions beyond every individual reading in that same family. The totals are 2,916 individual and 2,978 joint decisions. Adaptive use of unamplified readings in order of increasing |D| resolved all 4,608 given enough supplied observations. The median was 7 and the maximum 1,999. The largest |D| actually used was 13,511. On 187 inputs the first certificate used a relation. Independent real-ball calculations verified the supplied readings and each final certificate. Using N and the size envelope alone gave 11,890 genuine rounded readings on 2,722 of the 4,608 products for |D|≤2048. None constrained the arithmetic decision. On the challenge the same public test gave one rounded derivative, 473 at D=−3, under the balanced-size promise. An independent real-ball enclosure puts the derivative strictly between 473.02253 and 473.18848.

## The cost of coefficient precision

For squarefree N=pq, write Λ₂(N)=2 ln(p) ln(q), the individual coefficient of ζ″/ζ. Define Λ(x)=2 ln(x) ln(N/x). The arithmetic sign rule is p>t exactly when Λ₂(N)<Λ(t). In terms of x=ln(p/sqrt(N)), H=sqrt(N)cosh(x) and Λ₂=(ln N)²/2−2x². Differentiation gives

    −dΛ₂/dH = 4 ln(p/q)/(p−q).

The expression has the continuous value 4/sqrt(N) at equal factors. Its reciprocal is one fourth of the logarithmic mean, which lies between q and p by the mean value theorem. For k-bit factors the magnitude of this derivative therefore exceeds 4/2^k on the feasible interval. A coefficient interval of width W yields a possible half-sum interval of width strictly less than W·2^k/4. For a coefficient rounded to b binary fractional places with b≤k−2, there are at most 2^(k−b−2) allowed integer half-sums. A supplied coefficient rounded to k−2 fractional places suffices to determine H uniquely. This is a sufficiency result in the promised model. [Generalized von Mangoldt coefficients](https://dms.umontreal.ca/~andrew/PDF/Book.To1.4.pdf)

The midpoint window certifies a coefficient margin greater than K·2^(1−k). On the public challenge, absolute error at most 2^−989 would suffice to settle this cut, assuming balanced factors. For K=2^20 on the ordinary sample, error 2^−1003 suffices everywhere. These are guaranteed sufficient precisions. The actual precision needed may be substantially smaller.

Known-factor calibration supplied ordinary coefficients rounded to 1,022 fractional places for all 4,608 products. Every interval isolated a single exact H. With 1,002 fractional places the intervals contained 741,738 to 1,041,983 integers and one survivor apiece after local tests. Generating those readings relied on the disclosed factors. The challenge's coefficient at this precision was not obtained.

## Matched inputs at full width

In five separate 2048-bit pairs, the public integers differ only at bit 1, 511, 1024, 1536 or 2000 (least significant bit numbered 0). In each pair the larger factor lies on opposite sides of its own ordinary cutoff. For the first three pairs the integer cutoff is identical. The bit-1 examples are two units apart. These witnesses rule out any universal direction rule that discards the specified bit, even if it keeps all the others. A lower bound against algorithms that read all the bits does not follow. The construction starts with selected prime factors and solves a linear congruence to design test data. [Small gaps between products of primes](https://arxiv.org/abs/math/0609615)

A second matched pair has one preselected cutoff t=15·2^1020. Its larger primes lie at offsets −1,042,411 and +556,633. The two products share their first 1,022 binary digits. In both cases χ₋₄ marks the larger prime. The derivatives, both equal to ln(p) for their respective products, have identical rounded values at every fractional precision from 0 through 998 bits. The ordinary coefficients match at every such precision through 1,003 bits. The two coefficient distances to their own cutoff require respectively 1,006 and 1,007 bits for an error 2^−b strictly below that distance. We checked each comparison with 4,096-bit real balls. This puts a limit on those fixed-precision readings. The exact public integers in the pair differ.

## Literature and scope

Bower, Evans, Luo and Miller give exact finite local trace-set counts. Erra and Grenier analyze the Fermat geometry. Blake discusses a probabilistic bisection on the factor ratio. Shunia's 2026 preprint counts divisors with a prescribed binary prefix and claims subexponential time. Johansson's high-precision theorem fixes the character, whereas the omitted Euler factors in this experiment depend on N. The November Dirichlet GRH verification provides the zero-location statement used in earlier least-witness bounds. The algebraic signs and modular exclusions here are unconditional. The November 26 multilevel-descent preprint claims a separate expected subexponential factoring bound. Its results do not give the rounded values tested here. [Blake](https://arxiv.org/abs/2308.12290) · [Shunia](https://hexagonmath.org/2610.00711v1) · [Johansson](https://arxiv.org/abs/2110.10583) · [MIT verification](https://math.mit.edu/~drew/grh/) · [Multilevel descent preprint](https://crypto.sjtu.edu.cn/factoring.pdf)

## Reproduction

Use Python 3.11+, NumPy, python-flint 0.9.0, a C++17 compiler and GMP development headers. Run the commands in the study directory. Case-level results are under results/. The separate class-number implementation enumerates positive definite reduced primitive forms of each fundamental discriminant. The final derivative certificates are independently checked against finite Kronecker sums.

    python public_geometry.py
    python diagonal_trials.py
    python midpoint_margin.py
    python two_window_controls.py
    python challenge_bounds.py
    python independent_challenge.py
    python joint_characters.py toys
    python direct_slopes.py
    python joint_characters.py cohorts
    python adaptive_readings.py
    python coefficient_resolution.py supply
    python coefficient_resolution.py audit
    python verify_study.py
    python verify_precision.py

To reproduce the designed inputs, run generate_controls.py, common_midpoint.py and public_control_inputs.py in that order. To build the bit-flip examples, compile design_pair.cpp with g++ -O3 -std=c++17 design_pair.cpp -lgmpxx -lgmp -o design_pair. Run ./design_pair BIT results/bit-BIT.json OFFSET with stdin redirected from design-pool.txt. The (BIT,OFFSET) choices are (1,53), (511,997), (1024,301), (1536,2192), (2000,1011). prove_pairs.py records deterministic primality decisions and reuses existing checked records. To redo every prime proof, use a working copy without results/prime-proofs.json.

The paper can be rendered with Matplotlib and ReportLab using python make_report.py OUTPUT.pdf. Public input integers, author-created synthetic examples, and scripts are included for reproducibility. The archive contains no third-party papers.

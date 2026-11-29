# Faster semiprime factor recovery

The C++ solver combines six small-multiplier difference-of-squares searches, Brent's collision search and deterministic factorial blocks. On a promised input N = pq it returns both primes and verifies their product. On any composite it returns a nontrivial split. The program receives only N. Separate Python and Lean files develop a single-evaluation readout for the multiplication-network approach.

## Measured performance

| Product bits | Distinct inputs | Hybrid (s) | Blocks alone (s) | GNU factor (s) |
|---:|---:|---:|---:|---:|
| 40 | 5 | 0.001595 | 0.00327 | 0.00118 |
| 48 | 5 | 0.001871 | 0.008765 | 0.001074 |
| 56 | 5 | 0.002877 | 0.035048 | 0.001316 |
| 64 | 7 | 0.004372 | 0.147482 | 0.002013 |
| 72 | 7 | 0.019662 | 0.898311 | 0.006251 |
| 80 | 5 | 0.062959 | 4.668335 | 0.02277 |
| 88 | 3 | 0.150759 | — | 0.057843 |
| 96 | 3 | 1.033271 | — | 0.350616 |
| 104 | 3 | 4.408175 | — | 1.054978 |
| 112 | 3 | 9.035074 | — | 3.320422 |
| 120 | 1 | 26.185987 | — | 29.692344 |

All reported times are wall seconds from starting a process to obtaining its factors, including startup for GNU coreutils 9.7 and both C++ modes. Each input was timed once per method. The table gives the median across distinct inputs in each row, on a Linux AMD EPYC 9V74 host with GCC 14.2 and GMP. Ratios apply only to these implementations and fixtures. The raw file also records internal C++ times. Above 80 bits the ordinary balanced tests used the hybrid and GNU. The two constructed gap cases used the hybrid and a direct independent check of the successful multiplier. Block-only and general-purpose comparison timings were omitted for the gap cases.

The balanced fixtures used two different primes of equal bit length. SHA-256 labels select starting points in the top quarter of each input range, and the generator takes the next prime. The factors are below 2⁶⁴ and were checked independently. The test data for choosing the collision budget used separate labels. Each solver received only the product, and every returned pair was checked against the generated primes.

## Three 2,048-bit tests with known structure

| Prime lengths and construction | Successful search | Checks on winning multiplier | Checks over all six multipliers | Hybrid wall (s) |
|---|---|---:|---:|---:|
| 31 + 2,017, small prime | Brent collision | — | 11,904 | 0.139254 |
| 1,024 + 1,024, small q−p | Multiplier 1 | 193 | 1,153 | 0.038501 |
| 1,024 + 1,024, small 3p−2q | Multiplier 6 | 417 | 2,657 | 0.034449 |

The two balanced cases contain two certified 1,024-bit primes each. The generator deliberately made p close to q in the first case and 3p close to 2q in the second. The executable receives neither relation. The first satisfies q−p = 34 · 2⁵¹². The second satisfies 3p−2q = 79 · 2⁵¹² + 1. Its ordinary gap has 1,023 bits and its scaled gap has 519 bits. Its unscaled Fermat search would take 2.8375607 × 10^306 candidates, exactly (p+q)/2−⌊√N⌋ before rounding the displayed scientific notation. Its successful multiplier is 6. The reported tests on a winning stream exclude the other five streams and the bounded collision search. The table and raw file include total counts and wall time.

The unbalanced case used the 31-bit prime 1,913,917,751 and the 2,017-bit Proth prime q = 99,801 · 2²⁰⁰⁰ + 1. Each large prime in all three fixtures has the form K · 2ᵉ + 1 for an explicitly recorded odd K < 2ᵉ. The certificates verify a^((q−1)/2) = −1 modulo the proposed prime q. For any prime divisor ℓ of q, this forces 2ᵉ to divide ℓ−1. Such a divisor exceeds √q, proving primality. For the unbalanced fixture, a = 5. Independent balanced 2,048-bit random inputs were outside the experiment.

## The deterministic algorithm

For each m = 1, 2, 4, …, run up to 64m square tests for each of six multipliers, give a fixed-seed Brent search at most A m steps, then advance the block search. The default A is 1,024. Every candidate split is checked with integer arithmetic. Over the stages through m the total collision budget is A(2m−1). The block search alone guarantees termination for composites, including when every collision seed fails. The implementation uses batched gcds, one- or two-limb Montgomery products for odd moduli of at most 127 bits and GMP above that. The budget controls a genuine tradeoff. On the separate 80-bit budget-comparison inputs, the median internal times were 1245.0, 120.3 and 62.5 ms at A = 64, 1,024 and 4,096. On the 40-bit prime controls the corresponding values were 27.4, 62.2 and 130.3 ms. [Brent, BIT, 1980](https://maths-people.anu.edu.au/brent/pub/pub051.html)

Write P_m(u) as the product of the m consecutive odd candidates 2(u+j)+1 for 0 ≤ j < m. With Q_m(i) = P_m(mi), the first m samples cover every positive odd candidate below 2m², and

$$Q_{2m}(i)=Q_m(2i)Q_m(2i+1).$$

Q_m is a degree-m polynomial in i modulo N. Interpolate its samples at 0 through m to the missing indices through 4m+1, or truncate as soon as the required blocks cover √N. The interpolation implementation stores factorial residues at fixed byte width and retains only the needed coefficients of each packed product. Each gcd of a block product with N can reveal a proper factor. If the gcd equals N, inspecting the blocks and then the candidates in a block separates the factors. The first such block containing a prime divisor yields a proper gcd while its candidates are smaller than N. All blocks prior to the final one lie below √N, and the final rounding adds fewer than 2m candidate units. The finitely many smallest inputs are also covered directly. [Bostan, Gaudry and Schost, SIAM Journal on Computing, 2007](https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf)

The shift uses Lagrange interpolation. For x > m the value is

$$Q_m(x)=\frac{x!}{(x-m-1)!}\sum_{j=0}^{m}\frac{(-1)^{m-j}Q_m(j)}{j!(m-j)!(x-j)} \pmod N.$$

The inner sums are coefficients of one convolution. Each unreduced coefficient is at most (m+1)(N−1)², so byte-aligned integer packing with radix greater than that bound has no carries between coefficients. One GMP multiplication performs the convolution. Every denominator is checked for invertibility collectively via a gcd before use. An obstructing nonunit itself yields a split.

For the least prime divisor p, some stage with m = O(√p) covers p. At each stage there are O(m) modular operations and one integer convolution with O(m(log N + log m)) packed bits. With fast multiplication this is $\widetilde O(\sqrt p\,\log N)$ bit work and softly linear storage in the same quantity. The notation suppresses polylogarithmic factors in the bit work bound. For balanced semiprimes this yields the usual fourth-root upper bound up to logarithmic factors. If p ≤ N^(1/3) the same executable has a sixth-root bound up to logarithmic factors. More generally p ≤ N^(2/k) gives the kth-root bound. The fixed collision schedule preserves these guarantees.

## The sixth root from the gap between two multiples

The executable scans k = 1 through 6 on every odd non-square semiprime that survives the small-prime check. For each k it starts at the least integer X ≥ 2√(kN) of the appropriate parity. One stream per k covers every coprime allocation k = uv. Each stream tests 64m consecutive parity-compatible values per stage, advancing X by 2. The difference X²−4kN is updated by adding 4X+4. A square gives a split by taking the gcd of (X−√(X²−4kN))/2 with N. For an odd k, X is even. For an even k with coprime u,v, X is odd. [Lehman, 1974, as analyzed by Harvey](https://arxiv.org/abs/2010.05450)

At X = up+vq, the difference is (up−vq)². If k is coprime to N, that representation yields a proper factor. The number of checks in the relevant stream is bounded by

$$1+\frac{(up-vq)^2}{8\sqrt{uvN}}.$$

Indeed the displacement up+vq−2√(uvN) is (up−vq)²/(up+vq+2√(uvN)). Its denominator is at least 4√(uvN), and successive candidates differ by two. The integer theorem in Lean handles the initial ceiling. With a fixed list of six multipliers the extra work at each stage is O(m) tests on O(log N)-bit integers. If a stream needs J tests, the successful stage has m = O(J), hence all work through that stage is softly linear in J times the bit length. Combined with the small-factor method this gives

$$\widetilde O\!\left((\ln N)\min\left\{\sqrt p,\;1+\min_{u,v}\frac{(up-vq)^2}{\sqrt{uvN}}\right\}\right),$$

where p is the smaller prime and the inner minimum ranges over coprime positive u,v with uv ≤ 6 and coprime to N. The small-prime check handles the excluded divisibility cases. The statement includes the cost of the other streams, block shifts and bounded collision work.

| Time up to logarithmic factors | Sufficient scaled gap for a fixed u,v |
|---|---|
| N^(1/2) | O(N^(1/2)) |
| N^(1/3) | O(N^(5/12)) |
| N^(1/4) | O(N^(3/8)) |
| N^(1/5) | O(N^(7/20)) |
| N^(1/6) | O(N^(1/3)) |
| N^(1/h) | O(N^(1/4+1/(2h))) |
| Polynomial in the bit length | O(N^(1/4) (ln N)^d) for fixed d |

The first two rows describe the gap search in isolation. The block fallback already has a fourth-root worst-case bound up to logarithmic factors. Neither a fixed small gap nor a small scaled gap is guaranteed for all balanced prime pairs.

There is an exact geometric explanation. Set x = √(q/p) and s = √(u/v). Then

$$up+vq-2\sqrt{uvN}=\frac{v\sqrt N}{x}(x-s)^2.$$

For x in [1,√2], J early probes at one multiplier cover only a neighborhood of radius O(√J N^(−1/4)/√v) around each represented s. This also quantifies the limitation of adding more slopes. Suppose one tests the first J positions at every k ≤ H and wants these neighborhoods to cover the entire continuous interval. For J small enough compared to √N the radii are less than 1/4, so every contributing u is comparable to v, v = O(√H), and only O(v) numerators contribute for a given v. Summing the lengths gives O(√J N^(−1/4) H^(3/4)). Since H ≤ HJ, covering an interval of fixed positive length requires HJ = Ω(N^(1/3)). Larger J already costs at least this much. This is a geometric coverage bound for that uniform scanning strategy. Prime-product inputs are discrete, and faster algorithms can batch arithmetic across probes.

## One evaluation on a multiplication network

Let b be the bit length of N, w = ⌈b/2⌉ and B = 2ʷ. For N = pq with p ≤ q the eligible first factors are the proper divisors d < B. At least p qualifies because p² ≤ N < B². There are either one or two eligible divisors. A prime square contributes its root once. A multiplication network with widths w and b−1 excludes the trivial pairs by construction. The existing Rudich–Rousseau network instead fixes the high bits of its first operand to zero. It then includes 1, whose known contribution is subtracted. [Rudich and Rousseau, 2026](https://hexagonmath.org/2610.00600v1)

Choose M ≥ 2B. A local digit or group of digits contributing a to d receives weight 1 + Ma modulo M². Multiplication adds the digit contributions because the cross term is divisible by M². Summing over valid settings consequently gives a public residue Z = c + MS, where c counts the eligible first factors and S sums them. Both lie below M. Recover c and S by division with remainder. If c = 1, S is the smaller factor. If c = 2, the two factors are (S ± √(S²−4N))/2. The public power-of-two choice M = 2B uses at most b+3 bits per residue. The odd choice M = 2B+1 uses at most b+4 and permits division by powers of two in signed contraction identities. Ranks calculated specifically in characteristic three require a separate cost analysis over the enlarged ring. This is a packed form of the first-moment computation used in expectation semirings. [Li and Eisner, 2009](https://aclanthology.org/D09-1005/)

For N = 899 the factors are 29 and 31. With B = 32 and M = 64, the tensor network returns 3,842. Division by 64 gives S = 60 and c = 2. The discriminant is 4. On the identical schoolbook multiplication graph, the clamped prefix method used four forward evaluations and 1,032,472 scalar ring operations. The packed method used one evaluation and 942,553 such operations. These counts omit indexing, reductions, allocation and final integer decoding. The shape of each baseline table is reduced when a prefix bit becomes fixed.

Two other exact implementations are included. Over the field of three elements, mark the first-factor bits by indeterminates and differentiate the resulting formal sum of products at all ones. Each bit marginal is the exact number, between 0 and 2, of eligible factors having a one at that position. Their binary weighted sum is S. A reverse pass needs O(C) field operations for a given marked arithmetic circuit of C binary gates and stores intermediate values. In the Boolean network, retaining one feasible eliminated bit per table entry and following those choices backwards also gives a split. Multiplicative inputs were never pruned using their unknown factors. On 899 the Boolean method was the fastest of the four network methods. [Darwiche, A Differential Approach to Inference](https://arxiv.org/abs/1301.3847) · [Baur–Strassen theorem for arithmetic circuits](https://cse.buffalo.edu/faculty/atri/courses/matrix/matrix-vect-notes.pdf) · [Dechter, 1999](https://ics.uci.edu/~dechter/publications/r76A.pdf)

For the dense schoolbook representation, the first- and second-operand bits induce a complete bipartite subgraph through the AND constraints. At the first elimination of an operand bit all opposite operand bits are still adjacent. For odd N this forces a dense bucket of at least w bits in any such order before clamping. The one-pass extraction removes repeated evaluations while leaving this exponential tensor cost. The formal proof on the signed network establishes the value of its marked valid settings. The package contains no runtime certificate for executing its modified recursive contraction.

## How much faster can the root exponent converge?

A November 2026 preprint reports a zero-error randomized classical algorithm with worst-case expected bit time L_N[1/3,105]. Its guarantee is distinct from the deterministic guarantee of the executable above. A separate preprint reports expected L_N[1/3,2.97] under Dirichlet GRH. These are preprint results. The Google authors describe a companion Lean formalization for subsequent release. [Cogentic, Theorem 1](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/integer_factorization) · [Multilevel descent, Theorem 1.2](https://crypto.sjtu.edu.cn/factoring.pdf)

For any positive c in a bound of this form, write x = ln N and f(x) = c x^(1/3) (ln x)^(2/3). The effective exponent on N is c(ln x/x)^(2/3). The main term crosses N^(1/k) when x/ln x = (ck)^(3/2), so sufficient logarithmic input size grows on the order of k^(3/2) ln k. Optimizing f(x)−x/k bounds the root prefactors of the same expected-time algorithm.

At the large maximizer, f′(x) = 1/k gives x = (ck/3)^(3/2) ln x (1+2/ln x)^(3/2). Consequently ln x ∼ (3/2)ln k, x ∼ c^(3/2) k^(3/2)ln k/(2√3), and f(x)−x/k ∼ 2x/k. The derivative is eventually strictly decreasing. Bounded x contributes O(1). For a limsup time guarantee use c+ε and then let ε decrease to zero. Thus one can choose root prefactors satisfying

$$\mathbb E[T(N)]\le C_k N^{1/k},\qquad
\limsup_{k\to\infty}\frac{\ln C_k}{\sqrt{k}\ln k}\le\frac{c^{3/2}}{\sqrt3}.$$

Equivalently this yields $C_k=k^{O(\sqrt{k})}$ in expected time. The earlier deterministic envelope exp(3(log N)^(3/4)) yields $C_k=\exp(O(k^3))$ by direct optimization. A polynomial in k for one algorithm would give polynomial bit time by taking k = ⌈ln N⌉. The reported results leave that gap open. [Deterministic bound, Theorem 1.1](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/deterministic_factoring_l34)

## Reproduction

The C++ program requires a 64-bit GCC or Clang toolchain with unsigned 128-bit integers and the GMP C++ headers. Run the following in the extracted directory.

```sh
c++ -O3 -std=c++17 block_factor.cpp -lgmpxx -lgmp -o block_factor
./block_factor 899 10109733565296434921
./block_factor --blocks 899
c++ -O3 -std=c++17 test_arithmetic.cpp -lgmpxx -lgmp -o test_arithmetic
./test_arithmetic
python -m pip install numpy sympy
python verify_results.py
python check_network.py
python check_blocks.py --fast
python check_envelope.py
```

The CLI prints N, the two factors, number of interpolation shifts, largest shifted degree, largest sample index, internal seconds, collision iterations, restarts, successful path, total square tests, winning multiplier and its number of tests. A prime produces 1 and N. The full benchmark runs with `python check_blocks.py`. The separate budget study runs with `python check_budget.py`. GNU `factor` is optional for solver verification and is used as a reference when installed. Larger balanced examples require substantially more time than the fast suite. Each measured input, output and timing is in the JSON files.

OnePass.lean proves local weight multiplication, packet recovery, correct extraction of both readout fields, the block-doubling identity, coverage of all odd candidates, the block gcd divisibility property, the budget sum, the ordinary and scaled gap identities and their candidate bounds. WeightedNetwork.lean connects the marked settings of the pinned upstream multiplication network to the smaller prime. The end-to-end decoding theorem uses any M ≥ 2B. The Lean proofs concern these mathematical statements. Additional C++ arithmetic and interpolation tests check the implementation against independent GMP calculations and direct polynomial evaluation.

Use Lean 4.35.0 and a built clone of the upstream project at c91cc3f4947caca8977e81a5d14244f73b5ae2b1. Run `bash check_lean.sh /path/to/SubexponentialDeterministicFactoring`. The second proof adapts the public divisor bijection, whose Apache-2.0 license is included. [Upstream project](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring)

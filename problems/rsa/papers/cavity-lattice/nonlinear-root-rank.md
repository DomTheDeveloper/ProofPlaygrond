# Nonlinear residue rank: prime-power decomposition, paired cancellation and weighted image geometry

December 1, 2026 · @domthedeveloper

Companion to [Higher-Order Sawtooth Cavities](extensions.md) and [Exact Polynomial Floor Sums](polyfloor.md). Complete written proofs of three identities/algorithms, with explicit applicability conditions. No claim of publication priority, Lean verification, general factoring improvement, or RSA-280 factorization.

## 1. Complete-period nonlinear residue sums

For a prime \(\ell\), integer polynomial \(P\), and \(D=\ell^k\), let
\[
R(P,D)=\sum_{x=0}^{D-1}(P(x)\bmod D),
\]
with least nonnegative residues. On \(x=r+\ell t\), \(0\le r<\ell\), write \(P(r+\ell t)=c+\ell^vQ(t)\), where \(v\) is the minimum of \(k\) and the \(\ell\)-adic valuations of all nonconstant coefficients, and \(Q(0)=0\). Thus \(1\le v\le k\). If \(v=k\) the contribution is \(\ell^{k-1}(c\bmod D)\). Otherwise it equals
\[
\ell^{k-1}(c\bmod\ell^v)+\ell^{2v-1}R(Q+\lfloor c/\ell^v\rfloor,\ell^{k-v}).
\]

**Proof.** Euclidean division gives \(c=c_0+\ell^vc_1\) with \(0\le c_0<\ell^v\). The least residue of \(P(r+\ell t)\) modulo \(D\) is \(c_0+\ell^v((Q(t)+c_1)\bmod \ell^{k-v})\). There are \(\ell^{k-1}\) consecutive \(t\) values. Integer polynomials are periodic modulo their modulus, so these comprise exactly \(\ell^{v-1}\) complete periods. Summation proves the formula. Each recursion reduces \(k\) by at least one. If the normalized polynomial is nonconstant affine modulo \(\ell\), its derivative is a unit at every integer. It is bijective modulo \(\ell\); every image has a unique lift at each successive power since \(Q(t+j\ell^s)\equiv Q(t)+j\ell^s Q'(t)\pmod{\ell^{s+1}}\). Hence it permutes residues modulo \(\ell^{k-v}\), and its residue sum is \(m(m-1)/2\) for \(m=\ell^{k-v}\). This proves the shortcut without assuming global affineness modulo \(D\).

For the polynomial floor sum use \(S=(\sum P-R)/D\), with the polynomial sum given by the preceding paper's Newton representation. For a prefix of length \(n=qD+r\), the complete periods contribute \(qR\); the partial period must still be evaluated. A nearly complete period permits subtracting its short omitted tail. Arbitrary incomplete periods are not solved by this recurrence.

## 2. Paired cancellation by modular root rank

For positive integer \(h\), any integer polynomial \(P\) and inclusive integer interval \([L,U]\), 
\[
\sum_{x=L}^U(\lfloor(P(x)+h)/D\rfloor-\lfloor P(x)/D\rfloor)
=\sum_{j=1}^h\#\{x\in[L,U]:P(x)+j\equiv0\pmod D\}.
\]

**Proof.** For each \(x\), the left difference counts multiples of \(D\) in the half-open interval \((P(x),P(x)+h]\). They correspond bijectively to integers \(1\le j\le h\) satisfying the indicated congruence. Exchange two finite sums. This also holds for signed polynomial values. More generally, if \(h(x)\) is a nonnegative integer-valued function bounded by \(H\), replace the inner interval by its intersection with \(\{x:h(x)\ge j\}\) and sum from \(1\) to \(H\). For monotone \(h(x)\) each intersection is an interval (possibly empty), so an exact root-rank routine suffices.

**Exact prime-power root rank.** To count \(P(x)\equiv0\pmod{\ell^k}\) on \([L,U]\), split by \(x=r+\ell t\). A branch with \(P(r)\not\equiv0\pmod\ell\) has no roots. Otherwise every coefficient of \(P(r+\ell t)\) is divisible by \(\ell\); divide them by their maximal common \(\ell\)-power \(\ell^v\), capped at \(k\). Recursively solve the resulting polynomial modulo \(\ell^{k-v}\) on \([\lceil(L-r)/\ell\rceil,\lfloor(U-r)/\ell\rfloor]\). Modulus one contributes the number of integers in the transformed interval. Empty intervals contribute zero.

**Proof.** The branches are disjoint and cover all integers. The change of variable is a bijection between branch positions and transformed interval integers. Dividing the congruence by a common \(\ell^v\) is an equivalence, including \(v=k\); the latter makes every position in the branch a solution. Since \(v\ge1\), the recursion terminates. Induction on \(k\) proves exactness. For simple roots modulo \(\ell\), each root lifts uniquely and a path can be counted without expanding all represented positions; singular branches can require much more work. No unconditional polynomial-time bound in \(k\) is asserted.

**Taylor obstruction.** In the preceding curved-cavity construction the adjacent Taylor envelopes have common denominator \(D=L^{d+2}\) and numerator gap \(h(u)=Nu^{d+1}\). Even at \(u=1\) this is a 928-bit integer for RSA-280; the level-by-level formula is not a practical algorithm there. Also \(L\) need not be a known prime power. For composite \(D\), CRT combines root classes of its known coprime prime-power factors, but the Cartesian product of classes may be large and factoring \(D\) must be charged. We have not solved either compression of the numerator levels or arbitrary incomplete sums.

## 3. Exact image size of a weighted semiprime coordinate

Let \(\ell\) be odd, \(\gcd(N,\ell)=1\), \(\gcd(a,b,\ell)=1\), and
\[
I_k=\{ax+bNx^{-1}\bmod\ell^k:x\in(\mathbb Z/\ell^k\mathbb Z)^\times\}.
\]
If one weight is zero modulo \(\ell\), then \(|I_k|=(\ell-1)\ell^{k-1}\).
Otherwise put \(c=abN\), and let \(\chi(c)\) be its Legendre symbol. If \(\chi(c)=-1\), then \(|I_k|=(\ell-1)\ell^{k-1}/2\). If \(\chi(c)=1\), then
\[
|I_k|=\frac{\ell-3}{2}\ell^{k-1}+2+
(\ell-1)\sum_{j=1}^{\lfloor(k-1)/2\rfloor}\ell^{k-2j-1}.
\]

**Proof.** When one coefficient vanishes modulo \(\ell\), the other makes the map a permutation of units at level one with derivative a unit there; each image has a unique lift as in section 1. When both coefficients are units, set \(y=ax\); then \(K=y+c/y\). Thus \(K\) is in the image iff \(Y^2-KY+c\equiv0\pmod{\ell^k}\) has a root. Such a root is a unit since \(c\) is a unit. Completing the square is valid because \(\ell\) is odd, so this is equivalent to \(K^2-4c\) being a square modulo \(\ell^k\). At level one the involution \(y\mapsto c/y\) has \(1+\chi(c)\) fixed points; the fibers are exactly its orbits by the quadratic equation, giving \((\ell+\chi(c))/2\) images. Noncritical images have nonzero square discriminant and each of their \(\ell^{k-1}\) lifts is admissible by simple-root lifting. If \(c\) is nonsquare there are no critical images. If it is square there are exactly two critical residues. Choose their lifts \(K_0=\pm2\sqrt c\pmod{\ell^k}\); near either one the other linear factor of \(K^2-4c\) is a unit. The zero discriminant contributes one value at each critical lift. For positive valuation \(v<k\), a square must have \(v=2j\), and its unit part must be a square modulo \(\ell\), a condition sufficient by simple-root lifting. In the stratum \(K=K_0+\ell^{2j}u\), \(u\) ranges over the units modulo \(\ell^{k-2j}\). Its unit discriminant part is congruent to a fixed nonzero multiple of \(u\) modulo \(\ell\), so exactly \((\ell-1)\ell^{k-2j-1}/2\) values survive. Sum both critical branches and the \((\ell-3)/2\) noncritical level-one images. This proves the stated count.

For pairwise coprime moduli, CRT identifies the product image with the Cartesian product of the individual images, since unit source coordinates can be chosen independently. Write \(M=\prod\ell_i^{k_i}\), \(C=\prod|I_{k_i}|\). A contiguous weighted interval of \(W\) integer coordinates contains \(\lfloor W/M\rfloor C\) survivors in complete periods and at most \(\min(C,W\bmod M)\) in its remaining partial period. These are rigorous lower/upper bounds on the modular relaxation, not exact counts of true factors. Minimize the upper bound over positive primitive weights instead of simply minimizing \(W\). Integer hull extrema come from the endpoints and clamped stationary point of \(ax+bN/x\). A survivor is only necessary, not sufficient.

## 4. Verified experiments, December 1

AMD EPYC 9V74; GCC C11/GMP, -O3 -Wall -Wextra -Werror, Python independent checks. Wall times for subprocess examples include startup. CPU times for target probes include search work but not necessarily compilation or all setup.

- 1,200 seeded signed-polynomial comparisons of complete residue periods and prefixes passed. For \(P=x^2,D=2^{928}\), 927 recursive nodes, zero individually scanned positions, 0.004803 s; independently checked using valuation strata and the square classes of odd residues. \(x^5,D=2^{928}\): 186 nodes, 0.001361 s; also independently verified. Tested degree-six permutation modulo \(2^{928}\): one node, 0.000740 s. \(x^3,D=3^{600}\): 200 nodes, 0.001384 s. Large-period output is not an RSA factor.
- 1,400 signed-polynomial root-rank/paired-difference comparisons passed. On \(D=2^{928},P=x^2-2,h=1,[0,2^{927}-1]\), exact count 2, 1,854 nodes, 0.005804 s. Independent check: roots of \(x^2=1\bmod 2^{928}\) are the four standard classes, two in the given half.
- 2,400 exhaustive comparisons of the weighted image-size formula passed. Public RSA-280, under equal 464-bit factor-width promise, \(L=\lfloor\sqrt N\rfloor+1,\ U=\min(2^{464}-1,\lfloor N/2^{463}\rfloor), R=\lfloor\sqrt{LU}\rfloor\). Tested 9,975 primitive weight pairs per side, \(1\le b\le256,\lceil b/2\rceil\le a\le b\). \(M=207732826925239466725875\) (78 bits), from \(3^4,5^3,7^2,11^2,13^2,17,19,23,29,31,37,41,43,47\); \(\gcd(N,M)=1\). Lower half: width-optimal and survivor-optimal (1,1), survivor upper bound \(2^{437.293}\) (log scale rounded). Upper half: width-optimal (5,6), \(2^{442.299}\); survivor-optimal (1,1), \(2^{438.880}\), an additional 10.700x reduction. Python exact-integer weight-selection wall times 0.172 and 0.156 s. Neither half excluded.
- Four bounded direct intervals near \(L,R,U\), 262,144 positions each, total 1,048,576 positions; batch gcd with batches of 512, 0.311 CPU s; all gcds 1, intervals excluded. These are small local exclusions under the stated promise, not broad HiLo decisions.
- 38,304,000 weighted tips (offsets 256 through 4095 after \(\lceil2\sqrt{abN}\rceil\), 9,975 primitive pairs); modular square filters passed 57,320 candidates to exact square tests; 0.177 CPU s, no verified factor.
- Williams p+1 stage one, four bases 3..6, \(B_1=100000\), 38,368 prime-power steps, 0.745 CPU s, no factor. Floyd rho four seeds, 200,000 iterations, 1.193 CPU s, no factor.
- Montgomery ECM stage one, 24 Suyama curves, \(B_1=20000\), 54,288 prime-power steps, 4.469 CPU s, no factor; small controls recovered 101 and 1013. No ECM stage two or full GNFS run.

## 5. Cost ledger and scope

No persistent index: \(T_{\rm build}=0,\ S_{\rm index}=0\). For each polynomial recursion, setup includes coefficient parsing and prime-power construction; charge the branch expansions, valuations, normalizations and big-integer arithmetic to \(T_{\rm online}\). With \(V\) visited nodes, degree \(d\) and prime \(\ell\), a conservative arithmetic-operation bound is \(O(V\ell(d^2+dk+k))\), plus any direct residual prefix enumeration and input/output costs. This is an output-sensitive/node-sensitive bound; \(V\) can grow exponentially. Recursion depth at most \(k\), space \(O(kd)\) big integers plus arithmetic workspace (bit lengths must be charged; interval endpoints and result sizes can exceed \(\log D\)). Paired cancellation charges every level \(j\) and every visited root node. Prototype limits: degree at most 32, prime at most 97, exponent at most 4096, one million recursive nodes, residual prefix scan at most one million positions, paired numerator thickness at most 256. LIMIT is not an exclusion. For weighted image counts charge all tested weight pairs, modular exponentiations, prime-power arithmetic and CRT product arithmetic; the supplied small prime-power list is not a factorization oracle. \(T_{\rm verify}\) includes independent direct enumeration on small controls or independent class formulas, and exact gcd/divisibility tests on any reported factor. No measured peak RSS or amortized GNFS speed comparison is claimed. The bounded classical probes charge their sieve/curve setup and search steps; they do not have meaningful coverage of generic 464-bit factors.

The next theoretical target is simultaneous counting of many numerator levels in the paired cancellation identity, not repeatedly enumerating them. RSA-280 remains unfactored by these experiments. 

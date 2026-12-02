# Uniform arithmetic scaling and the remaining selector cost

By **Dom the Developer** · December 2, 2026

## 1. Width conventions

Use `w` for the number of bits in the input/product word, `n` for the cap on
each factor's bit width, and `B=2^n` for the factor-field radix. The published
packing uses `w=2n` and promises distinct primes `2<=q<p<B`. In the user's
sequence of `2^k`-bit inputs through 8192 bits, `w=2^k`; it is the bit count,
not the integer modulus. Modular arithmetic at precision `w` uses modulus
`2^w`.

The factor-field promise is a restriction: not every semiprime with at most
`2n` bits has both factors below `2^n`. Any extension to all semiprimes of a
given product length must explicitly address unequal factor widths.

## 2. A complete uniform precision-doubling theorem

Let `a` be odd. If `a*x=1+2^r*e`, put

\[
 x'=x(2-ax)\pmod {2^{2r}}.
\]

Then `a*x'=1 mod 2^(2r)`. The exact identity before reduction is

\[
 1-a\{x(2-ax)\}=(1-ax)^2=2^{2r}e^2.
\]

Reduction of `x'` modulo `2^(2r)` preserves this congruence. Starting from
`x=1` at one-bit precision, each update doubles the number of correct low
bits. At arbitrary target precision `w`, cap the last update at `w` bits.
There are `ceil(log2 w)` updates. This is a uniform proof for all widths;
8192-bit precision requires 13 updates from the one-bit initial inverse.
It is an update count, not a count of individual bit operations.

The partner is then

\[
 F_{N,w}(a)=N x\bmod 2^w.
\]

Thus the free-operand partner map has a compact uniform arithmetic evaluator.
This is the familiar Newton/Hensel inverse, here connected explicitly to the
partner graph. Brent and Zimmermann give the p-adic inverse iteration and
its multiplication-time analysis in Section 2.5, pp. 65–66 [S1]. No novelty
claim is made for the inverse algorithm.

### Total work rather than number of stages

The cost statement takes `N` and `a` as `w`-bit residues. Reading or reducing
longer input encodings is an additional cost. Let `M(t)` be a valid bit-operation upper bound for multiplying `t`-bit
integers. Additions, truncations, and shifts cost `O(t)`. Each update at
target precision `t` uses a constant number of such products; all operands
can be reduced to that precision first. Consequently

\[
 C(2r)\le C(r)+cM(2r)+O(r).
\]

There is one recursive inverse computation, not two. Suppose `M(t)/t` is
nondecreasing and `M(2t)=O(M(t))`. Then, for `w=2^k`,

\[
 \sum_{j=0}^{k}M(2^j)
 \le M(w)\sum_{j=0}^{k}2^{j-k}<2M(w).
\]

The same bound up to a constant holds for general `w` by rounding up to the
next power of two. The final multiplication by `N` gives total `O(M(w))`.
With schoolbook multiplication this is `O(w^2)`. With the existence theorem
of Harvey and van der Hoeven, `M(w)=O(w log w)` in the multitape Turing model,
it gives an asymptotic `O(w log w)` evaluator [S2]. That theorem supplies no
practical crossover promise at any of the requested widths.

For a particularly transparent exact cost model,

\[
 \sum_{j=0}^{k}(2^j)^2=(4^{k+1}-1)/3.
\]

Multiplication workspace must also be counted: the inverse uses
`O(w)+S_M(w)` live bits if the multiplication routine uses `S_M(w)` workspace
and older stage buffers are reused. There is a constant-size uniform program,
no stored table indexed by all odd inputs, and no exponentially large ANF
expansion. This explains rigorously why ANF degree growing linearly in width
does not imply expensive arithmetic evaluation.

## 3. Uniform decoder reduction and the six costs

For each width, let a builder produce a transition description `D_w`. Allow a
per-input setup, evaluation of `T(D_w,x)`, a stopping test, and a terminal
decoder. If their worst-case costs are respectively `T_build(w)`,
`T_setup(w)`, `T_step(w)`, `T_stop(w)`, and `T_decode(w)`, and at most `L(w)`
iterations are needed, the total cost from an unprepared width is bounded by

\[
 T_{\rm build}+T_{\rm setup}
 +L(T_{\rm step}+T_{\rm stop})+T_{\rm decode}+T_{\rm verify}.
\]

If each quantity is polynomial and correctness holds for every input in the
promised factorization class, this composition is a uniform polynomial-time
factoring algorithm for that class. This is a direct simulation theorem,
not an assertion that such quantities have been bounded in the route work.
If the graph is built separately for each input, its construction belongs in
the per-input total. If width preprocessing is amortized across `Q` inputs,
its per-query charge is `T_build/Q`; it has not disappeared.

| Quantity | What must be included |
|---|---|
| `T_build` | Width-dependent generation, enumeration, graph synthesis, compilation, and writing the representation. |
| `T_setup` | Reading the specific input, input-dependent preprocessing, and any required index loading. Lazy loading must instead be charged to the accesses that perform it. |
| `T_online` | Transition evaluation, memory accesses, stopping, and terminal decoding; `L` alone is not this quantity. |
| `T_verify` | One candidate check needs multiplication and comparison, `O(M(w))`, to verify nontrivial factors with product `N`. Proving that arbitrary outputs are themselves prime is an additional task unless supplied by the promise/proof. |
| `S_index` | The stored graph/table/program description. Constant-time word-RAM lookup does not make this storage free. |
| `S_peak` | Maximum simultaneous representation, input, arithmetic scratch, query state, and loading/verification workspace under the declared memory model. |

An autonomous mathematical state consisting of one current word does not
make the program description, arithmetic scratch space, or physical address
space disappear. The no-extra-route-state theorem and a bound on all machine
memory are different statements.

The partner evaluator proves `O(M(w))` only after an odd operand `a` is given.
It does not choose that operand. Indeed `F_N(N)=1` and `F_N(1)=N` modulo the
precision. More generally, any classical algorithm using polynomially many
partner queries and polynomial additional work can simulate those queries
using this evaluator with polynomial overhead. A partner oracle therefore
does not by itself supply an unaccounted computational resource. This still
leaves room for a useful structural factor-selection algorithm; none is
proved by the evaluator alone.

Conversely, a factoring algorithm can compute the factor endpoint efficiently,
but that observation alone does not construct a one-bit autonomous route
without additional state. Do not assert equivalence with that stronger
routing constraint without proving the converse construction.

## 4. Exact all-pair size and explicit-table obstruction

Let `P_n=pi(2^n)` for `n>=2`; the endpoint `2^n` is not prime. The number of
ordered-by-size distinct-prime pairs is exactly

\[
 K_n={P_n\choose2}=P_n(P_n-1)/2.
\]

Unique factorization gives a different product root for each pair. For any
of the field encodings `A(p,q)=2^n p+code(q)`, with `0<=code(q)<2^n`,
`pq<2^n p<=A(p,q)`, so each route has at least one nontrivial transition.
For a disjoint family of simple routes with lengths `ell_i`,

\[
 E=\sum_i\ell_i\ge K_n,\qquad
 V=E+K_n,\qquad E+K_n\le2^{2n}.
\]

The last inequality is necessary for packing, not sufficient. If every route
is shortest, `E<=2n K_n`; this is conditional on simultaneous existence.

An explicit sparse list with one uncompressed current-word key and one
flipped-bit index for each active word uses
`E*(2n+ceil(log2(2n)))` bits before framing and index overhead. A dense array
of flip-or-stop symbols uses `2^(2n)*ceil(log2(2n+1))` bits. A dense array of
complete successors uses `2n*2^(2n)` bits. These are representation-specific
counts, not lower bounds on every possible compressed arithmetic program.
Writing an explicit representation already takes at least its output length
in a bit model. Thus explicit all-pair enumeration cannot scale polynomially
in `n`, regardless of whether the subsequent route is short.

The prime number theorem [S3] gives

\[
 K_n\sim\frac{2^{2n}}{2(n\log2)^2},\qquad
 K(w)\sim\frac{2^{w+1}}{w^2(\log2)^2}\quad(w=2n).
\]

Therefore width doubling has asymptotic table-size ratio

\[
 \frac{K(2w)}{K(w)}\sim2^w/4.
\]

This is entirely different from a polynomial arithmetic recurrence. It is
not a factoring lower bound: a compact formula may represent exponentially
many input/output pairs without listing them.

### A rigorous finite bound through 8192 bits

Rosser–Schoenfeld Corollary 1, equation (3.5), states
`pi(x)>x/log x` for `x>=17` [S4]. Since `log 2<7/10`, for `n>=5` put

\[
 R_n=\left\lfloor\frac{10\,2^n}{7n}\right\rfloor.
\]

Then `P_n>=R_n+1` and hence

\[
 K_n\ge R_n(R_n+1)/2.
\]

This integer lower bound is exact and computable without enumerating primes
or factoring any number. The companion JSON records it for power-of-two
product widths through 8192. In particular, at `w=8192,n=4096`, it proves
`K_n>=2^8168`. This is a lower bound on the number of separate active-root
entries in an explicit table for the existing bounded-pair promise. It is
not an estimate of elapsed factoring time and not a lower bound on compact
uniform decoders. The first small exact counts are `K_2=1`, `K_4=15`,
`K_8=1431`, and `K_16=21395611`.

## 5. Classical and quantum context, with models kept separate

The standard general number field sieve analysis gives the **heuristic**
bound

\[
 \exp\{((64/9)^{1/3}+o(1))(\log N)^{1/3}
                          (\log\log N)^{2/3}\},
\]

which is subexponential but superpolynomial in the bit length. This statement
is the analysis of Buhler–Lenstra–Pomerance [S5], not an unconditional
worst-case theorem. One rigorous deterministic bound is Harvey–Hittmeir's
`O(N^(1/5) log(N)^(16/5)/(log log N)^(3/5))` bit operations [S6]; it is
exponential in the bit length. These are sourced upper bounds, not proofs
that faster classical algorithms are impossible, and neither is being
implemented in this project.

Shor proves polynomial-time factoring in the quantum model [S7]. Current
primary context includes Pilatte's 2026 unconditional theorem: a circuit
with `O(w^(3/2) log(w)^3)` gates and `O(w log(w)^3)` qubits, used
`O(sqrt(w))` times, together with randomized polynomial-time classical
postprocessing, finds a nontrivial divisor with constant success probability
[S8]. Multiplying the call count by the circuit size gives
`O(w^2 log(w)^3)` total quantum gates under that theorem's model. The
per-call bound must not be reported as the total algorithm cost. This is
quantum theory, not a classical no-extra-state graph construction or a
practical elapsed-time prediction.

## 6. Primary sources checked

- **[S1] Brent and Zimmermann, Modern Computer Arithmetic**, Section 2.5,
  pp. 65–66; Newton/Hensel inversion, and distinction from general-modulus
  extended-gcd inversion. Author-hosted book:
  <https://members.loria.fr/PZimmermann/mca/mca-cup-0.5.5.pdf>.
- **[S2] Harvey and van der Hoeven, Integer multiplication in time O(n log n)**,
  Annals of Mathematics 193 (2021), 563–617. Multitape Turing bit model:
  <https://annals.math.princeton.edu/2021/193-2/p04>.
- **[S3] D. J. Newman, Simple Analytic Proof of the Prime Number Theorem**,
  American Mathematical Monthly 87 (1980), 693–696. Original proof:
  <https://doi.org/10.1080/00029890.1980.11995126>.
- **[S4] Rosser and Schoenfeld, Approximate formulas for some functions of
  prime numbers**, Illinois Journal of Mathematics 6 (1962), 64–94,
  Corollary 1, equation (3.5), p. 69. Original paper:
  <https://doi.org/10.1215/ijm/1255631807>;
  scan <https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf>.
- **[S5] Buhler, H. W. Lenstra Jr., and Pomerance, Factoring integers with
  the number field sieve**, Lecture Notes in Mathematics 1554 (1993), 50–94:
  <https://doi.org/10.1007/BFb0091539>;
  author repository <https://hdl.handle.net/1887/2149>.
- **[S6] Harvey and Hittmeir, A log-log speedup for exponent one-fifth
  deterministic integer factorisation**, Mathematics of Computation 91
  (2022), 1367–1379: <https://arxiv.org/abs/2105.11105>.
- **[S7] Shor, Polynomial-Time Algorithms for Prime Factorization and
  Discrete Logarithms on a Quantum Computer**:
  <https://arxiv.org/abs/quant-ph/9508027>.
- **[S8] Cédric Pilatte, Unconditional correctness of recent quantum
  algorithms for factoring and computing discrete logarithms**, Forum of
  Mathematics, Pi 14 (2026), e5, published 9 February 2026, Theorem 1.1:
  <https://doi.org/10.1017/fmp.2025.10023>.

## Verification boundary

The identities and reductions in these notes are complete written arguments.
The small counts and integer finite bounds in the companion JSON have an
independent elementary computation. The prime-distribution input is the
cited theorem, not re-proved in Lean here. No new complexity Lean module,
all-width efficient factor selector, large-instance factor recovery, or
cryptographic target experiment is supplied by this audit.

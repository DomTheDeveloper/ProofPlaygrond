# Precision Doubling and the Cost of Reverse Multiplication

By **Dom the Developer** · December 2, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Claim register](CLAIMS.md) ·
[Lean project](../../lean/projects/reverse-route-scaling/) ·
[Reproduction code](../../code/reverse-route-scaling/) ·
[Evidence](../../artifacts/reverse-route-scaling/) · [Web overview](index.html)

**Next paper:** [Euclidean Descent in Reverse Multiplication](../reverse-route-blocks/)
develops exact affine rectangle counting and direct selection of the least
compatible witness through 4096-bit coordinate precision, with 43 new public
Lean theorems. All 4,042 fixed small `N`-only controls recover their factors.
[Code](../../code/reverse-route-blocks/) ·
[Lean project](../../lean/projects/reverse-route-blocks/) ·
[Evidence](../../artifacts/reverse-route-blocks/).
No 4096-bit factorizer or polynomial-cost global selector is claimed.

This paper completes the formal degree theorem, proves and repairs the
four-bit top-slot routing obstruction, and gives a uniform scaling rule for
modular partner evaluation through arbitrary precision. **196 new public
theorems are kernel checked in Lean 4.35.0.** The supplied-operand arithmetic
was independently checked on 832 cases through 8192-bit precision. Efficient
selection of an ordinary factor from the product alone remains open in this
construction.

## What is now proved

| Result | Scope and evidence |
|---|---|
| Full degree classification | An end-to-end theorem for the actual odd modular partner map at every width at least three; 128 new public theorems. |
| Four-bit obstruction and optimal repair | Individually shortest disjoint routes are impossible for the fixed top-slot encoding. A complete 64-edge family attains the exact optimum, using one current eight-bit word; 37 new public theorems. |
| Exact block extension | Every choice of the first high block has exactly one compatible second block. The complete modular family has exactly `2^d` extensions for `d` added bits. |
| Doubling formula | If `M=2^m`, `pq ≡ N (mod M)`, and `c=(N-pq)/M`, then `v = p^(-1)(c-qu) mod M` gives the unique compatible second high block. |
| Uniform inverse iteration | Newton's update squares the error, doubles precision, and computes the same partner map used in the graph analysis. The block and Newton modules contain 31 new public theorems. |
| Arithmetic work recurrence | A formal weighted-stage bound, plus a written bit-cost analysis, gives `O(M(w))` supplied-operand partner evaluation under the stated multiplication-cost assumptions. |

The [integrated receipt](../../artifacts/reverse-route-scaling/lean-verification.json)
records all source hashes, all 196 public axiom audits, a clean rebuild of
13 reused dependency modules and 13 new mathematical modules, and a successful
normal Lake build. Only `propext`, `Classical.choice`, and `Quot.sound` occur in
the audited dependencies. There are no unfinished proofs, custom axioms,
`native_decide`, or `bv_decide` calls, and compilation produced no warnings.

## A scaling rule for `w = 2^k` bits

Let an odd operand `a` be supplied. Start with `x=1` at one-bit precision and
apply

\[
 x' = x(2-ax)\pmod {2^{2r}}
\]

when `x` is an inverse modulo `2^r`. The identity

\[
 1-a x'\equiv (1-ax)^2\pmod {2^{2r}}
\]

proves that the next inverse is correct at twice the precision. After `k`
updates, it is correct at `w=2^k` bits. Then multiply by the supplied target:
`F_N,w(a)=N*x mod 2^w`.

With operands truncated to the current precision, the work obeys

\[
 C(2r)\le C(r)+O(M(2r)),\qquad C(w)=O(M(w)).
\]

Here `M(w)` is the cost of multiplying two `w`-bit integers, with the regularity
assumptions stated in the paper. This gives quadratic time with schoolbook
multiplication and asymptotic `O(w log w)` with the theoretical fast
multiplication bound. The familiar inverse method is credited to the existing
Newton/Hensel arithmetic literature; no priority claim is made.
Primary references are Brent and Zimmermann's
[Modern Computer Arithmetic, Section 2.5](https://members.loria.fr/PZimmermann/mca/mca-cup-0.5.5.pdf)
and Harvey and van der Hoeven's
[integer multiplication theorem](https://annals.math.princeton.edu/2021/193-2/p04).

At **8192 bits**, the evaluator takes **13 doubling updates**, each operating
on increasingly large integers. Thirteen is an update count, not a bit-operation
count. In the archived Python run:

| Precision | Updates | Median partner evaluation | Peak traced evaluation allocation |
|---:|---:|---:|---:|
| 1024 bits | 10 | 5.319 microseconds | 1272 bytes |
| 2048 bits | 11 | 13.078 microseconds | 2292 bytes |
| 4096 bits | 12 | 39.776 microseconds | 4336 bytes |
| 8192 bits | 13 | 126.267 microseconds | 10796 bytes |

These measurements use an independently supplied odd operand and target;
they do not measure factor recovery. The memory column is `tracemalloc`
allocation during evaluation, with inputs already allocated. It is not total
process memory or evidence of an implementation without scratch space.
See the [benchmark receipt](../../artifacts/reverse-route-scaling/arithmetic/kernel_benchmark.json).

## What doubling leaves to select

Set `M=2^m` and take an odd low-prefix pair `p,q` satisfying
`pq ≡ N (mod M)`. Write larger words as `P=p+M*u`, `Q=q+M*v`. Expansion gives

\[
 PQ\equiv N\pmod {M^2}
 \iff pv+qu\equiv (N-pq)/M\pmod M.
\]

Consequently each of the `M` choices of `u` has exactly one compatible `v`.
The formula computes the second block efficiently; it does not determine the
first block. These are modular extensions. Exact ordinary multiplication,
nontriviality, and the desired factor bounds are additional conditions.

This separates two tasks with different present status: partner evaluation
has a uniform arithmetic algorithm, while a polynomial-cost rule selecting
the correct nontrivial factor from `N` alone has not been proved. Starting the
partner map at the residue of `N` gives the trivial orbit `N ↔ 1`.

## The no-extra-state routing result

For the four-bit factor domain `2 <= q < p < 16`, use
`E(p,q)=16*p+(14 if q=2 else q-1)`. The routes for `(11,2)` and `(13,2)`
would both have to use word 158 if both were shortest and all routes were
vertex-disjoint. Thus at least one must detour. The complete Hamming lower
bound is 62; the forced detour raises it to 64, and the published family
attains 64.

The repaired route is `22 → 23 → 31 → 63 → 191 → 190`. It temporarily toggles
bit zero of the existing eight-bit word and later restores it. The complete
decoder has 15 routes, 79 distinct words, and maximum route length seven.
One fixed transition uses only the current word, and seven applications
recover both factors on the promised domain. The full
[route table](../../artifacts/reverse-route-scaling/obstruction/route_table.md)
and [proof](../../lean/projects/reverse-route-scaling/FourBitTopRemedy.lean)
are included.

This refutes the all-width conjecture that this particular top-slot encoding
always permits all routes to be shortest. It also supplies a counterexample
to requiring every useful transition to decrease the endpoint distance.
It does not refute complete memoryless routing: the repair demonstrates that
property at the same width.

## Full algebraic degree at arbitrary width

For odd `N` and `w >= 3`, the exact Boolean ANF degree of the actual map
`a ↦ N*a^(-1) mod 2^w` on odd input words is

\[
\deg F_{N,w}=\begin{cases}
\max(1,w-3),&N\bmod8\in\{1,7\},\\
\max(1,w-4),&N\bmod16\in\{5,11\},\\
\max(1,w-5),&N\bmod16\in\{3,13\}.
\end{cases}
\]

The theorem now includes the actual bit functions, ANF semantics, parity
argument, arithmetic normalization, and affine degree invariance. Its
8192-bit corollary gives **8189, 8188, or 8187**, respectively, without
enumerating a truth table. The main declarations are
`ReverseRoutes.DegreeBridge.oddPartner_degree_all_width` and
`ReverseRoutes.DegreeBridge.oddPartner_degree_8192` in
[OddPartnerDegree.lean](../../lean/projects/reverse-route-scaling/OddPartnerDegree.lean).
High ANF degree is compatible with compact arithmetic evaluation and is not
a general circuit or factoring lower bound.

## Why the explicit table cannot be the large-width representation

With factor cap `2^n`, the number of distinct prime pairs is exactly
`K_n = pi(2^n)*(pi(2^n)-1)/2`. A table representing each active root separately
therefore needs at least `K_n` records. The published explicit prime-count
bound yields at least **`2^8168` active-root records** when `n=4096` and the
packed word has 8192 bits. This excludes scaling the exhaustive table format
to the requested width.

The conclusion is representation-specific. An implicit graph can have an
exponential state universe and a compact transition program. A successful
scaling theorem must bound construction, per-input setup, transition work,
stopping, decoding, verification, stored description, and peak workspace.
Short routes alone do not bound these costs. The balanced factor-field
promise also does not cover every semiprime of a given product bit length.

## Reproduction and scope

Run the commands in the [code README](../../code/reverse-route-scaling/README.md)
and the [Lean README](../../lean/projects/reverse-route-scaling/README.md).
The standalone TeX source can be built with two runs of
`pdflatex -no-shell-escape -halt-on-error paper.tex` in this directory using
a complete TeX Live installation. All 12 pages of the published PDF were
visually inspected; the [review receipt](../../artifacts/reverse-route-scaling/paper-verification.json)
and [published-data check](../../artifacts/reverse-route-scaling/paper-data-verification.json)
record the distinct verification steps.
The [claim register](CLAIMS.md) separates formal theorems, written cost
arguments, bounded measurements, and open selection/routing questions.
The earlier [atlas](../reverse-route-atlas/) and
[follow-up](../reverse-route-followup/) remain historical snapshots; this
publication closes their degree-formalization gap and the four-bit
solver-only obstruction gap. Prepared with AI assistance.

## Paths forward

The next theorem must supply a uniform factor-selection or implicit-routing
rule and account for its complete cost. A promising candidate must explain
which high block to choose, prove that exact-factor constraints survive the
choice, and retain the current-word-only transition model if that restriction
is claimed. The precision-doubling evaluator and the exact extension formula
are available as verified components of that future construction.

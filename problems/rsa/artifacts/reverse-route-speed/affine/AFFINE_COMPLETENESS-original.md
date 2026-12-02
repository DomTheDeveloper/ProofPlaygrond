# Complete direct traversal of affine multiplication rows

Public byline: **Dom the Developer**.

## What changed

The original control recursively splits rectangles, counts the compatible
modular points, extracts singleton witnesses, and finally checks ordinary
products. The selected replacement visits each possible smaller-factor
row directly. Once its low prefix is fixed, there is at most one possible
larger-factor block in that row. Updating this block takes one addition
and one mask. No rectangle count or witness query is required.

`affine_recovery.solve(N, stats=None)` is a complete **bounded** control for
distinct odd primes of the same bit length. Its input guard requires an
integer `15 <= N < 2^32`. No target command line is provided. The fixed
audit generates factors only to establish expected answers; the solver
receives `N` alone. It has no cache, inverse table, or cross-case state.

Passing a dictionary selects an independently checked instrumented path.
The timed affine path contains no work-counter updates.

## Deriving the factor width from N

Suppose `N = pq`, with `2^(n-1) <= q < p < 2^n`, both odd primes. Then

\[
2^{2n-2}\le N<2^{2n}.
\]

The bit length of `N` is therefore either `2n-1` or `2n`, so the solver
recovers the correct width as `n = ceil(bit_length(N)/2)`.

Put

\[
m=\lceil n/2\rceil,\qquad M=2^m,\qquad
L=2^{n-1},\qquad H=2^n-1.
\]

Both true factors are strictly less than `M^2` because `2^n <= M^2`.
Consequently their base-`M` block coordinates lie in `[0,M)`.

## Sound product bounds

Let

\[
q_h=\lfloor\sqrt N\rfloor,\qquad
q_l=\max(L,\lceil N/H\rceil),\qquad
p_l=\max(L,\lceil N/q_h\rceil).
\]

The smaller true factor satisfies `q <= q_h`. Since the larger factor is
at most `H`, the identity `q=N/p` also gives `q >= ceil(N/H)`. The larger
true factor satisfies `p=N/q >= N/q_h`, hence `p >= ceil(N/q_h)`.
Thus every true answer lies in

\[
q_l\le q\le q_h,\qquad p_l\le p\le H.
\]

All three bounds depend on `N` alone. The refined trial-division control
uses exactly the same smaller-factor lower bound, isolating the value of
that pruning rule from the value of the affine traversal.

## The unique affine candidate in a row

Every odd smaller factor has a unique odd low prefix
`a = q mod M`, where `1 <= a < M`. For that prefix, let

\[
x=a^{-1}\pmod M,\qquad
b=Nx\bmod M,\qquad
c=(N-ab)/M.
\]

The inverse exists because `M` is a power of two and `a` is odd. Since
`N-ab` is divisible by `M`, `c` is an integer. A possible factor pair can
be written

\[
q=a+Mu,\qquad p=b+Mv.
\]

Expanding the product and dividing by `M` gives

\[
c=av+bu+Muv.
\]

Reduction modulo `M` yields

\[
v\equiv A+Bu\pmod M,\qquad
A=xc\bmod M,\qquad B=-xb\bmod M.
\]

Since `0 <= v < M`, each `u` has exactly one modularly compatible
candidate `v=(A+Bu) mod M`. The next row has

\[
v(u+1)=(v(u)+B)\bmod M.
\]

The implementation computes remainders with `& (M-1)` because `M` is a
power of two. This is exact integer arithmetic.

## Why the traversal cannot miss the true factors

For each odd prefix `a`, the first scanned smaller factor is

\[
q_{\mathrm{start}}=q_l+((a-q_l)\bmod M).
\]

It is the least integer at least `q_l` that is congruent to `a` modulo
`M`. The progression `q_start, q_start+M, ...` through `q_h` therefore
visits every allowed `q` with that prefix exactly once. Prefixes whose
first term exceeds `q_h` are empty and are skipped before inversion.

The vertical bounds are

\[
v_l=\left\lceil\frac{p_l-b}{M}\right\rceil,\qquad
v_h=\left\lfloor\frac{H-b}{M}\right\rfloor.
\]

Here `H mod M = M-1`, so `v_h = floor(H/M)` independently of `b`. The
code uses this identity to avoid recomputing an upper division for each
prefix. The lower bound is `(p_l-b+M-1)//M`, the exact ceiling formula
for an integer numerator.

For the true prefix and true `u`, the affine congruence reconstructs the
true canonical `v`, which passes these bounds. The final ordinary product
test then accepts it. The control accepts only when `p*q == N`, so a
false modular candidate cannot become a false factorization. A semiprime
with distinct prime factors has exactly one unordered nontrivial factor
pair, so the accepted ordered answer is the expected `(p,q)` with `p>q`.

Primality is a domain assumption for uniqueness, not a primality test
hidden in the recovery routine. The audit also checks all odd integers
below `2^14` against a refined trial control to exercise empty cases,
squares, and integers with several possible pairs.

## Cost and the remaining scaling barrier

There are at most `M/2` odd prefix classes. The row progressions partition
the odd values in `[L,q_h]`, so the total number of rows examined cannot
exceed `2^(n-2)`. The sound product bounds can reduce this interval but do
not make its worst-case size polynomial.

Each nonempty prefix requires one modular inverse and a fixed number of
`O(n)`-bit arithmetic operations. Each visited row requires a fixed number
of additions, masks, comparisons, and at most one ordinary multiplication.
Using conservative schoolbook bounds gives

\[
O\!\left(2^{\lceil n/2\rceil}n^3+2^n n^2\right)
\]

bit operations for the unbounded mathematical family. In terms of the
product bit length `ell` (which is approximately `2n`), this is

\[
O\!\left(2^{\ell/4}\ell^3+2^{\ell/2}\ell^2\right)
\]

up to fixed factors from rounding. The actual program deliberately
accepts only inputs below `2^32`; this expression describes the traversal
rule rather than claiming an implemented large-input solver.

The algorithm holds a constant number of `O(n)`-bit integers, apart from
integer-arithmetic internals and optional instrumentation. A constant
number of integers is still additional working state; this is not a
one-current-word transition construction.

## Baselines, controls, and rejected variants

The original three sources are retained byte-for-byte in `original/`.
`box_baselines.py` contains an instrumented port with only its validation
cap and message changed, plus an otherwise equivalent version with work
counters removed. The audit checks the instrumented mathematical body by
AST equality after the validation guard. This separates algorithm changes
from the cost of dictionary counter updates.

The selected solver does not use a lookup table. Exploratory lookup-table
timings omitted per-call inverse construction and therefore are not the
selected cold per-input result. Exploratory Euclidean witness jumps and
modular gap skipping were correct on the complete small domain but slower
than straight row traversal there. They were excluded from the release
candidate. Their temporary code remains in `prototype_affine.py` for
inspection; it is not a claimed fastest method or benchmark dependency.

The local receipt is preliminary: seven repetitions per complete-domain
input, shuffled input order, rotating method order, fixed source hashes,
and separate untimed work counts. The independent benchmark must decide
whether the candidate remains faster on held-out synthetic inputs.
Any gain over the old boxes must also be compared with both plain and
equally pruned trial division. No polynomial factoring or 4096-bit
recovery claim follows from this optimization.

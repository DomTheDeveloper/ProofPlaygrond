# Completeness of the bounded Fermat wheel

By **Dom the Developer**. December 2, 2026.

This is a written proof for the finite search implemented in
[factor_pair.py](../../../code/reverse-route-speed/factor_pair.py). It
separates mathematical coverage from the implementation and Lean audits.

## 1. Domain and width

Assume `N = p*q`, where `p >= q` are odd primes of the same bit length `n`.
The interface additionally requires `15 <= N < 2**32`. Let

\[
L=\operatorname{bitlength}(N),\quad
\ell=2^{n-1},\quad h=2^n-1.
\]

Because `2**(2*n-2) <= N < 2**(2*n)`, we have
`L` in `{2*n-1, 2*n}`, so the code recovers `n = ceil(L/2)` from `N` alone.
Thus `ell <= q <= p <= h` describes the promised factors' correct window.
Primality is needed for the promised unique nontrivial pair, not for the
algebraic coverage argument below.

Let `q0` be the smallest odd integer at least

\[
\max\left(\ell,\left\lceil N/h\right\rceil\right).
\]

The true smaller factor obeys `q >= q0`, since `p <= h`. It also obeys
`q <= floor(sqrt(N))`. Therefore the early empty-window return when
`q0 > floor(sqrt(N))` cannot discard a promised pair.

## 2. A complete finite midpoint interval

Set

\[
x_*=(p+q)/2,\quad y_*=(p-q)/2.
\]

Both are integers, `y_* >= 0`, and `x_*^2 - y_*^2 = N`. Consequently
`x_* >= ceil(sqrt(N))`, the initial unfiltered midpoint.

For the upper endpoint, the exact identity

\[
N+q_0^2-q_0(p+q)=(p-q_0)(q-q_0)\ge0
\]

gives `p+q-q0 <= floor(N/q0)`, because the left-hand side is an integer and
`q0` is positive. Hence

\[
x_*\le
\left\lfloor\frac{\lfloor N/q_0\rfloor+q_0}{2}\right\rfloor
=x_{\rm stop}.
\]

The interval from `ceil(sqrt(N))` to `x_stop` therefore includes the true
midpoint and is finite. The core upper-bound inequality is checked by the
Lean theorem `midpoint_stop_bound`; deriving `q0` from the input promise is
the written argument above.

## 3. The wheel cannot skip an exact square gap

Let `K = 128` and let

\[
S_K=\{r^2\bmod K:0\le r<K\}.
\]

A midpoint residue `t` is allowed for target residue `z` precisely when
`(t*t-z) mod K` belongs to `S_K`. If `x*x-N=y*y`, then the residue of `x`
is allowed. The condition is necessary, not sufficient; the loop still
performs an exact integer square test.

For every odd target residue there is an allowed midpoint residue. Indeed,
for an odd integer representative `z`,

\[
\left(\frac{z+1}{2}\right)^2-
\left(\frac{z-1}{2}\right)^2=z.
\]

Thus both the least nonnegative offset to an allowed residue and the least
positive jump to the next allowed residue exist within a full period. The
published table contains these values for all 64 odd target residues and
128 midpoint residues. The independent audit regenerates every value from
the definition, checks minimality, and follows all 64 complete cycles.

The first offset selects the earliest allowed integer at or above the
start. Each positive jump selects the next allowed integer. Induction
therefore shows that every allowed midpoint in the finite interval is
visited exactly once. In particular, the true `x_*` is never skipped.

## 4. Gap invariant, success, and termination

Initialize `delta = x*x-N`. For each jump `d`, compute the following using
the old `x`:

\[
\delta'=\delta+d(2x+d),\qquad x'=x+d.
\]

Then `delta' = x'^2-N`. Since `x >= ceil(sqrt(N))` and the loop advances,
the square-root argument is always nonnegative. At the true midpoint,
`isqrt(delta)` returns `y_*` and the exact square check succeeds. The
candidate `(x+y, x-y)` lies in the promised window and has product `N`,
so the explicit range and product checks accept it.

Conversely, every returned pair passes those range and exact-product
checks. The procedure does not claim that an arbitrary pair is prime.
For a product of two distinct odd primes, the ordered nontrivial factor
pair is unique. For other accepted integers it may return another valid
equal-width factor pair or `None`.

Each jump is strictly positive and the stop is finite, so the loop either
returns a verified pair or terminates after exhausting the interval. The
argument proves completeness on the stated promise without supplying a
factor or a correct route to the solver.

## 5. Cost and limits

For a promised pair, let

\[
D=(p+q)/2-\lceil\sqrt N\rceil.
\]

The unfiltered interval through the answer contains `D+1` midpoints; the
wheel performs at most that many exact square tests. In real arithmetic,

\[
\frac{p+q}{2}-\sqrt{pq}
=\frac{(\sqrt p-\sqrt q)^2}{2}
=\frac{(p-q)^2}{2(\sqrt p+\sqrt q)^2}.
\]

This explains why close factors can be easy for this method. Equal bit
lengths alone do not imply a polynomial bound on that distance in `L`.

For an elementary arithmetic implementation with `O(L^2)` integer square
roots and multiplication, a conservative cost through the answer is
`O((D+1)*L^2)`, plus preparation. The complete bounded search has the
exponential envelope `O(2**(L/2)*L**2)`. These are written algorithmic
upper bounds under the stated arithmetic model, not a verified complexity
analysis of Python's particular `isqrt` internals, a tight lower bound, or
a runtime prediction.

The fixed wheel has 16,384 payload bytes independent of `L`; increasing
this fixed modulus changes constants rather than proving polynomial
factoring. Apart from that table, the mathematical iteration maintains a
constant number of `O(L)`-bit integers, plus the integer library's scratch
space. Interpreter/object overhead and measured allocation windows are
reported separately in the benchmark receipt.

## 6. Evidence boundary

The Lean project checks difference-of-squares certificates, odd midpoint
coordinates, parity, the gap update, the stop inequality, and generic
residue exclusion. It does not verify the entire Python program or the
specific byte-table representation. The independent code audit covers
all odd integers in `15 <= N < 2**14` and every wheel entry; the matched
experiment recovers all 4,417 fixed synthetic products, up to an actual
32-bit `N`. Neither result establishes recovery at 4096 bits.

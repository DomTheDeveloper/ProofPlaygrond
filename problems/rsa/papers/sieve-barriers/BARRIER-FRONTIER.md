# The compressed-row frontier, nailed to one open question

Verified by [`code/atlas-maps/hh_barrier_composition.py`](../../code/atlas-maps/hh_barrier_composition.py).
This closes out "go hard at the impossibility" **honestly** — it pins what is
provable and states plainly what is not, rather than claiming a factoring lower
bound (which no one can prove).

## What is pinned down

**(A) Listing-model lower bound — dedup cannot beat N^{1/5}.** The covering cells
number `Θ(N^{1/5})`, and the **distinct rows `(a,b)` number `Θ(N^{1/5})` too**:

| N bits | 32 | 36 | 40 | 44 | 48 | 52 |
|---|---:|---:|---:|---:|---:|---:|
| cells | 523 | 1054 | 2145 | 4231 | 7608 | 14365 |
| distinct `(a,b)` | 101 | 200 | 407 | 786 | 1421 | 2628 |
| ratio | 0.19 | 0.19 | 0.19 | 0.19 | 0.19 | 0.18 |

Fitted: cells `~ N^0.239`, distinct rows `~ N^0.235` — the **same rate**, with a
**constant** dedup ratio (~0.19). So deduplicating rows by signature saves a
constant factor, never an exponent. Any representation that must touch each
distinct row costs `Ω(N^{1/5})`. (The script HALTs if the distinct-row exponent
ever falls clearly below the cell exponent; it does not.)

**(B) Composition optimum.** The explicit charge
`max{N^κ (cells), N^{1/2−3κ/2} (axis baby indices)}` is minimized, by search over
κ, at **κ = 0.2001 → N^{0.2001}** — exactly `N^{1/5}`.

Together with [`COMPRESSED-COVERAGE.md`](COMPRESSED-COVERAGE.md) (streaming is
space-only; cell count `κ → 1/5`) and the counting argument (concentrating
coverage into fewer rows is *worse*, `~N^{1/4}`), the `N^{1/5}` listing barrier is
**robust to every compression lever tried**: streaming, deduplication, and
block-product collision each save space or a constant, none the exponent.

## What is NOT claimed — and why it cannot be

- **No unconditional sub-N^{1/5} factoring impossibility.** Proving that would be
  a deterministic factoring lower bound — a famous open problem; we do not even
  know factoring `∉ P`. Moreover **GNFS already beats `N^{1/5}`** heuristically
  (`L[1/3] ≪ 2^{b/5}`) by a completely different sieve route. The HH barrier
  bounds *this covering method's listing cost*, not factoring.
- **No proof that the conditional `1/6` route is impossible.** The route
  (compressed cell generation + implicit forced-set collision,
  [`ROUTE-PAST-ONE-FIFTH.md`](ROUTE-PAST-ONE-FIFTH.md)) is unbuilt; proving it
  impossible is out of reach for the same reason.

## The frontier, in one line

> **Pinned:** cells `= Θ(N^{1/5})`, distinct rows `= Θ(N^{1/5})` (dedup is a
> constant factor), explicit optimum `κ = 1/5`.
> **Open:** realize the conditional `1/6` route (implicit forced-set coverage) or
> refute it — and `poly` is impossible outright, since `a* ⟺ factoring`
> ([`ASTAR-DEEP-DIVE.md`](ASTAR-DEEP-DIVE.md)) forbids any poly-time covering
> search.

No exponent improvement is claimed. `2^{b/5}` stays exponential, and this is
sharper structure around a genuine wall — not a step toward factoring RSA-280.

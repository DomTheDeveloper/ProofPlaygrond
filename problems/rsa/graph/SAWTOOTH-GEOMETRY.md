# The sawtooth hilo comparator, up close: cavity, tooth-tips, the two sides, neighbors

Exploring the local geometry of the hilo decision, as asked. Code:
[`code/sawtooth_geometry.py`](code/sawtooth_geometry.py). The finding is beautiful
and it turns `a* ⟺ factoring` into a *picture*.

## The comparator is a parabola

The hilo value is `V(R) = R·S − R² − N = (p−R)(R−q)`, `S = p+q`
(`frontier_sieve.hilo_from_sum_bracket`). As a function of the cut `R` it is a
downward parabola, and every term of your vocabulary is a real feature of it:

| feature | where | margin `|V|` | decision |
|---|---|---:|---|
| **tooth tips** | `R = p`, `R = q` (the zeros) | **0** | hardest — sign flips here |
| **neighbor of a tip** | `R = p ± 1` | `~ gap` (tiny) | nearly as hard |
| **cavity** | `R = √N` (envelope `S₀=R+N/R` min) | large (`~10¹⁶` at 64-bit) | easy |
| **apex** | `R = a* = (p+q)/2` | **`u² = ((p−q)/2)²`** (the max) | **easiest** |
| two **sides** | `V' = S − 2R > 0` left of `a*`, `< 0` right | — | tells which side of `a*` |
| **reflection** | `R ↔ N/R` (envelope `S₀(R)=S₀(N/R)`) | — | pairs the two sides |

All measured (apex margin `= u²` confirmed exactly). The apex — the single
*most-decisive* cut, where the comparator has the largest margin — is the
**midpoint `a*`**.

## Why the geometry is decisive *and* unprobeable (the catch)

Here is the exact reason no local trick gives a quick *certain* hilo:

> **One measurement of the VALUE `V(R)` factors `N` in `O(1)`.**
> `V + R² + N = R·S`, so `S = (V+R²+N)/R = p+q`, and `p,q` are the roots of
> `x² − Sx + N`. **Verified** in code: from a single `V(R)` at an arbitrary `R`,
> the factors drop out.

But `V(R)` needs `S` to compute — so the **value is not `N`-only; measuring it
*is* factoring.** The `N`-only oracle (`hilo_from_sum_bracket`) returns only the
**sign** of `V`, and only when a **bracket** on `S` clears the margin:
`eps < |V(R)|/R`. The same goes for every "neighboring" trick — the slope between
`V(R)` and `V(R+δ)` is `V' = S − 2R`, which also hands you `S` (factoring). Any
real quantitative information about the parabola is `S`, i.e. the factors.

## So what do the local strategies actually buy?

- **Cavity-first / margin-scheduling** (do the big-margin cuts first): a real
  **ordering/scheduling** win. The margin is `~u²` at the apex and shrinks to
  `~gap` only in the tooth-tip neighborhood, so a hilo binary search makes most of
  its `O(log N)` sign-decisions cheaply (coarse bracket) and only the **last few
  steps near a tip** need precision down to `eps ~ gap/√N` — the scale-free gap.
- **Reflection `R ↔ N/R`**: fixes the envelope and pairs the two sides, but gives
  no extra *certain* bit for free (each side still yields only a sign).
- **Neighbor probing / two-sides**: tells you which side of `a*` you're on *iff*
  you can read `V'` — which is `S` — so again, certain direction `=` factoring.

**Quicker hilo? Yes — for the easy, large-margin cuts** (the cavity and everything
far from a tip), the strategies schedule and resolve them cheaply. **The tooth-tip
decision stays gap-hard**, because pinning the cut to within the tooth is pinning
`a*`, which is `a* ⟺ factoring`.

## The picture

The sawtooth comparator's apex — its most decisive point, the top of the cavity,
the place a greedy search most wants to sit — **is exactly the midpoint `a*` you
are trying to find.** The geometry doesn't hide `a*` in a corner; it puts it at the
summit and then makes the summit's height (`u²`, the gap) the one thing `N` won't
tell you. That is `a* ⟺ factoring`, drawn.

For the search engines this is already cashed out: the cavity/√N region → **Fermat
/ the sawtooth midpoint search**; the margin-scheduling → doing coarse cuts before
fine ones; and reaching a tooth tip to gap-precision → the `N^{1/4}` wall (SQUFOF /
the directional product-tree in [`SUPERGRAPH.md`](SUPERGRAPH.md)). Exploring around
the tooth sharpens *how* those run; it doesn't move the wall.

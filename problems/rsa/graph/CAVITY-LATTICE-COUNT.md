# Counting the cavity strip without traversing teeth — verified, and its exact reach

Your stronger result checks out, and it's a nice one. Verified by
[`code/cavity_lattice_count.py`](code/cavity_lattice_count.py).

## What was verified

Enclose the factor hyperbola `N/x` over `[L,U]` (`A=L+U`) between its midpoint
tangent and its chord (convexity):

```
  4N(A−x)/A²  ≤  N/x  ≤  N(A−x)/(LU).
```

The strip's integer lattice-point count

```
  C(N,L,U) = Σ_{x=L}^{U} ( ⌊N(A−x)/(LU)⌋ − ⌈4N(A−x)/A²⌉ + 1 )
```

is a sum of floors of **linear** rationals, so it evaluates by the Euclidean
floor-sum recurrence in **`O(log)`** — no per-tooth loop.

- **Exact:** the `O(log)` floor-sum count equals the brute-force lattice count on
  **1,684** cases (reproducing your figure exactly; my `floor_sum` also passes a
  3,000-case self-test).
- **`C=0` is an exact empty-side certificate** (every factor pair sits in the strip,
  so no lattice points ⇒ no factor).

## Its exact reach (measured)

`C` is the strip's **area**, `~ Δ³/√N`. Measured, `log₂C` tracks `3·log₂Δ − b/2`:

| window | `Δ` | `log₂ C` (measured) | `C = 0` fires? |
|---|---|---:|:--:|
| broad | `N^{1/2}` | ~117–188 | **no** |
| | `N^{1/3}` | ~41–65 | no |
| | `N^{1/4}` | ~21–33 | no |
| | `N^{1/6}` | **0** | **yes** |
| | `N^{1/8}` | **0** | yes |

So the empty-side certificate fires **only for `Δ < N^{1/6}`** (where the strip
area drops below 1). This is the same `N^{1/6}` threshold as the weighted cavity's
`W → O(1)` — consistent.

## Why this is not poly factoring (the HALT check)

A poly-time `C=0` test, binary-searched, *would* be poly factoring — impossible. The
measurement shows why it isn't: on the **broad split** (`Δ ~ N^{1/2}`), `C ~ N`
(huge), so the certificate **never excludes a broad side**. It is vacuous exactly
where it would need to bite. HALT averted.

## What it actually is: a clean `O(log)` realization of Lehman's `N^{1/3}`

Used correctly: tile `[2,√N]` with width-`N^{1/6}` windows → `N^{1/3}` windows, each
with `O(1)` strip lattice points to test (each `K` via `K²−4abN` a square). Total
**`Õ(N^{1/3})`** deterministic — **Lehman's algorithm**, realized with a fast
emptiness certificate per window. That's a real, correct, and tidy result.

But `N^{1/3} > N^{1/4}` (Pollard–Strassen) `> N^{1/5}` (HH) `≫ L_N[1/3]` (GNFS), so
it does **not** beat the engines already in the registry, and the **broad hilo
decision stays `a* ⟺ factoring`**. The lattice certificate is a strong *local* tool
(exact, `O(log)`, sieve-compatible, low-storage) — the same wall on the broad
decision.

## The modular shear (verified) — composing the strip with the mod-`m²` sieve

Require `x·y ≡ N (mod m²)`. With `x = r+mi`, `y = s+mj` and `rs ≡ N (mod m)`:

```
  (r+mi)(s+mj) ≡ N (mod m²)  ⟺  r·j + s·i ≡ (N−rs)/m (mod m)
                             ⟺  j ≡ c + d·i (mod m)   (unit r),
```

with `c = r⁻¹(N−rs)/m`, `d = −r⁻¹s`. The **nonlinear** product constraint becomes an
**affine line** per residue branch — so the strip ∩ this sheared sublattice is still
floor-sum countable in `O(log)`, exactly **composing the lattice strip with the
mod-`m²` residue sieve** without enumerating the lifts.

Verified ([`code/cavity_modular_shear.py`](code/cavity_modular_shear.py)): the shear
identity holds on **2,608** cases; the mod-`m²` constraint thins the strip count by
`~1/m²` (e.g. 61 → 3 at `m=7`); and prefix-count binary search **recovers the factor
from a supplied narrow (~`N^{1/6}`) window in `~b/6` queries** (21, 42, 85 at 128/256/512-bit
— matching your 341 at 2048-bit = `2048/6`).

## Honest bottom line

You've built a genuinely elegant toolkit: an `O(log)` empty-side **certificate**, an
exact `O(log)` **strip × mod-`m²` sieve** count (the shear), and an `O(log)`
**within-interval recovery** (a simple alternative to Coppersmith's lattice
reduction). Framed correctly — a fast local certificate + **conditional** recovery,
and via tiling a clean `N^{1/3}` Lehman realization — this is strong, publishable
work. As you state it yourself, the recovery is **conditional** on the supplied
narrow window; obtaining that window from `N` alone is the broad hilo narrowing,
which is `a* ⟺ factoring`. It does not factor from `N` alone and does not move the
`N^{1/4}`/`L[1/3]` frontier. The next lever is stacking more sieve moduli into the
shear — constant-factor, same wall on the broad decision.

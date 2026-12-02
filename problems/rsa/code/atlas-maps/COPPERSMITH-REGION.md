# The Coppersmith region oracle: the N^{1/4} wall, measured and extended

Going harder on the one real lever (a public, poly-time factor-locator) means
building the strongest tool that exists and pinning its wall exactly. That tool
is Coppersmith/Howgrave-Graham. This module (`coppersmith_region.py`, on the
repo's exact-LLL `residue-lifts/lattice_recovery.py`) turns it into a REGION/EMPTY
oracle, measures its sharp `N^{1/4}` wall, and genuinely extends it with a
residue-class hybrid. Verified (`all_ok`).

## 1. The strongest public region/empty oracle, and its exact wall

`region_oracle(N, lo, hi)` returns **found** `p` or, for width `<= ~N^{1/4}`,
**empty** — a public, polynomial-time decision on whether `N` has a factor in the
window. It is the strongest such oracle known. Its wall is Coppersmith's
determinant bound, and the measurement is unambiguous (window `2 N^beta` around
the true factor, 170-bit `N`):

| `beta` | 0.18 | 0.22 | **0.26** | 0.30 |
| --- | ---: | ---: | ---: | ---: |
| found / 4 | 4 | 4 | **0** | 0 |

The transition is **exactly at `beta = 1/4`**. Below it the oracle always
recovers; above it, never. And emptiness is **sound**: over 15 windows placed
away from both factors (width `<= N^{1/4}`), `15/15` were certified empty with
`0` false "found".

## 2. The residue-class extension (new): width `M * N^{1/4}`

The honest core of the "combine two weak evaluators" hybrid. If, in addition to a
window, one knows `q ≡ r (mod M)`, substitute `q = r + M z`; the monic shift
`f(z) = z + r M^{-1} (mod N)` has the small root `z0=(q-r)/M` modulo the divisor,
so Coppersmith on `z` recovers it when `|z0| <= ~N^{1/4}`. The recoverable
`q`-window therefore widens by a factor `M`, to `~ M * N^{1/4}`.

Verified: with only **12 bits** of `q mod M` (`M = 2^12`), recovery succeeds on
`q`-windows of width `~ M * N^{1/4}` that plain Coppersmith cannot touch —
`4/4` at both 128- and 170-bit `N` (and the `M=1` baseline recovers only the
`~N^{1/4}` window). The hybrid decoder is real and now in the repo.

## 3. Why this pins the open problem (and does not cross it)

Both faces of the frontier are now a single, sharp statement:

- **Window width.** The oracle covers windows of width `~N^{1/4}`. Covering the
  factor domain `q in [sqrt(N/2), sqrt N]` (width `~sqrt N`) needs
  `~sqrt N / N^{1/4} = N^{1/4}` oracle calls — the box. A poly-time oracle for a
  window of width `N^{1/4 + eps}` would give `N^{1/4 - eps}` factoring — i.e. it
  would **improve Coppersmith's bound**, which is believed essentially tight for
  this problem.
- **Residue bits.** `M` genuine bits of `q mod M` cut the calls to `N^{1/4}/M`.
  Killing the exponent needs `M ~ N^{1/4}` *public* gap-residue bits produced with
  **vanishing density** — the same wall the residue sieve (density
  `prod (ell+(N|ell))/(2 ell)`, non-vanishing) does not cross.

So the two open doors — "a wider-than-`N^{1/4}` public window" and "`~N^{1/4}`
public gap-residue bits with vanishing density" — are the *same* wall, now stated
exactly. The decoder side is maxed out and verified; the public information side
is the breakthrough that remains. No crack; RSA-280 stands.

### Sources
Coppersmith, *J. Cryptology* 1997; Howgrave-Graham (1997); May, survey of
Coppersmith's method (2010). Exact LLL + Howgrave-Graham:
`residue-lifts/lattice_recovery.py`. Oracle, wall, and residue extension:
`coppersmith_region.py`.

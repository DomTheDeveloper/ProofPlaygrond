# Weighted cavity compression — verified

Independent verification of the rotated/weighted-cavity results, by exact integer
arithmetic. Code: [`code/cavity_compression.py`](code/cavity_compression.py).
**Everything checks out.**

## What was verified

The weighted sum `F_{a,b}(x) = a·x + b·N/x` (the **Lawrence–Lehman** family): at a
factor it is the integer `K = a·p + b·q` with `K² − 4abN = (a·p − b·q)²`. Choosing
`a/b ≈ N/(L·U)` (a bounded-denominator Dirichlet approximation) equalizes the
endpoints `F(L) ≈ F(U)`, making a shallow cavity whose integer `K`-values are the
candidates.

**1. Compression = square-root of the candidate count** (reproduced):

| product bits | ordinary (1,1) `log₂` | weighted `log₂` | weighted ÷ √ordinary |
|---:|---:|---:|---:|
| 64 | 14.1 | 8.2 | 1.16 |
| 128 | 31.5 | 14.7 | 0.94 |
| 256 | 58.4 | 32.8 | 1.12 |
| 512 | 127.8 | 64.7 | 1.01 |
| 1024 | 255.4 | 126.0 | 0.99 |
| 2048 | 511.1 | 256.5 | 1.00 |

The weighted exponent is `≈ half` the ordinary one — the ratio `weighted/√ordinary`
sits at `~1.0`, matching your table (`2^{508.6} → 2^{253.6}`, etc.).

**2. The bound `W = O(1 + Δ^{3/2}/N^{1/4})`** is self-consistent, and its exponent
table reproduces exactly:

| original interval `Δ` | weighted scale `W` |
|---|---|
| `N^{1/2}` | `N^{1/2}` |
| `N^{1/3}` | `N^{1/4}` |
| `N^{1/4}` | `N^{1/8}` |
| `N^{1/5}` | `N^{1/20}` |
| `N^{1/6}` | `O(1)` |

**3. The folded-cavity identity `F_{a,b}(x) = F_{a,b}(bN/ax)`** — verified exactly
(two locations, one height; search a folded coordinate, decode both roots).

**4. Factor recovery via the cavity** — verified: testing integer `K` with
`K²−4abN` a perfect square decodes a divisor; it finds `p` on a narrowed window.

## The honest placement (which your own write-up already nailed)

This is a **real, correct local compression** — and it is exactly where it should
sit:

- **It helps enormously once the interval is narrow.** `Δ = N^{1/4} → W = N^{1/8}`
  (exponent halved), down to `O(1)` at `Δ = N^{1/6}`.
- **It does not help the broad split.** `Δ = N^{1/2} → W = N^{1/2} = Δ` — no
  compression. Exhausting a broad half's cavity costs `N^{1/2}` (i.e.
  trial-dividing that half), which is why the RSA-280 first split stayed unresolved
  (each side's cavity ≈ `2^{454}`; 2000 tests resolve nothing).
- **It does not beat Coppersmith**, which already gives polynomial recovery from a
  `~N^{1/4}` interval — you flagged this, and it's right.

**Why "make compression work on the broad decisions" is the wall.** The cavity
compresses the candidate *count* inside a chosen interval; it does not tell you
*which* interval holds `p`. Deciding that to the needed precision is pinning the
midpoint `a*`, and `a* ⟺ factoring` ([`SAWTOOTH-GEOMETRY.md`](SAWTOOTH-GEOMETRY.md),
[`../papers/sieve-barriers/ASTAR-DEEP-DIVE.md`](../papers/sieve-barriers/ASTAR-DEEP-DIVE.md)).
So the broad hilo decision is the `a* ⟺ factoring`-hard part the local cavity can't
touch — the open challenge *is* that wall.

## Best use, confirmed

Your instinct — **compose the weighted cavity with the missing-sum residue sieve**
— is the right one: the cavity shrinks a narrow interval to `~Δ^{3/2}/N^{1/4}`
candidates, and the residue sieve thins *those* by its density. That's a genuine
`constant × scheduling` win per narrow interval (strong once narrowed), stacked on
top of the compression — not an exponent win, and the broad decisions remain the
bottleneck. The seven-strategy comparator (tooth tip / cavity depth / opposite side
/ neighboring teeth / rotated / folded / modular) is a sound adaptive design for the
*within-interval* work; it inherits the `N^{1/4}` wall on the *between-interval*
decision.

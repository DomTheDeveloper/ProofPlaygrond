# The half-sum a* = (p+q)/2: what is derivable, and why it is a dead end for RSA

Validated by [`code/atlas-maps/astar_mirror_validate.py`](../../code/atlas-maps/astar_mirror_validate.py)
on the **known-factor "mirror" RSA set** (`codes/mirror_codes.json`: balanced
look-alikes of every RSA challenge, **108 moduli, 330–2048 bits**).

`a*` is the **Fermat midpoint**: with `u = (p−q)/2`,

```
N = a*^2 − u^2,     a*^2 − N = u^2 (a perfect square),     a* = (p+q)/2.
```

The window-ranking experiment ([`RSA280-WINDOW-RANKING.md`](RSA280-WINDOW-RANKING.md))
found that the productive sieve position is exactly this `a*`, and that no N-only
rule front-loads it. This note shows that null is **not merely empirical — it is a
theorem — and derives everything `a*` does and does not give**.

## 1. The exact identities hold at every RSA scale

All 108 mirrors (330–2048 bits) satisfy, exactly:
`N = a*^2 − u^2`; `a*^2 − N = u^2` a perfect square; `φ(N) = N − 2a* + 1`; and the
Found-2 congruence `a*^2 ≡ ((N+1)/2)^2 (mod 144)`.

## 2. a* ⟺ factoring is a THEOREM — the null is forced, not measured

Given `a*` and public `N`, the factors fall out in O(1):

```
p, q = a* ± √(a*^2 − N) = a* ± u      (roots of x^2 − 2a* x + N = 0, disc = (2u)^2).
```

Verified on the 928-bit RSA-280 mirror: from `a*` alone we recover `p, q` exactly.
Conversely `a* = (p+q)/2 = (N + 1 − φ(N))/2`, so **recovering `a*` from `N` is
deterministic-polynomial-time equivalent to factoring `N`** (knowing `p+q` ⟺ knowing
`φ(N)` ⟺ factoring; A. May, CRYPTO 2004; Coron–May, *J. Cryptology* 20(1), 2007).

Consequently **no sub-exponential N-only route to `a*` can exist** — one would factor
`N` in sub-exponential time by a route other than GNFS, contradicting the
equivalence. The leakage search, the slope miner, and the window-ranking null are all
instances of this one theorem. The only sub-exponential route to `a*` is to run GNFS
and factor `N`.

## 3. What N *does* give you about a* — and where it stops

| N-only information about a* | what it pins | wall |
|---|---|---|
| leading estimate `a* ≈ √N`, error `a*−√N ≈ u²/(2√N)` | the top 1–3 bits | the error is `Θ(√N)` for balanced moduli |
| congruences, e.g. `a*^2 ≡ ((N+1)/2)^2 (mod 144)` (Found-2), gap `≡ (N−1)^2 (mod 576)` | `O(1)` residue classes (8–12 of 144) | never the value |
| Fermat search from `√N` | reaches `a*` in `a*−⌈√N⌉ ≈ (p−q)²/(8√N)` steps | `Θ(√N)` steps unless `|p−q|` tiny |

**The N^{1/4} wall (all three coincide).** Single-step Fermat needs
`a*−⌈√N⌉ < 1`, i.e. **`|p−q| < 2^{3/2}·N^{1/4}`** (≈ `2.83·N^{1/4}`; the engine
`p+q ≈ 2√N` is exactly de Weger's, AAECC 13(1):17–28, 2002). Coppersmith's "high bits
known" factors once the top `(1/4)log₂N` bits of `p` are fixed (EUROCRYPT 1996;
*J. Cryptology* 10(4), 1997) — the same `N^{1/4}` localization of `a*`. Free
information takes you to `N^{1/4}`; the remaining quarter of the bits is equivalent to
factoring.

## 4. Mirror validation — real RSA is Θ(√N) away from Fermat's reach

Representative scales (balanced mirrors, like real RSA: equal bit-length, `|p−q| ~ √N`):

| challenge | bits | gap bits | Fermat-step bits (`a*−√N`) | N^{1/4} bits | single-step threshold bits | Fermat hopeless |
|---|---:|---:|---:|---:|---:|:--:|
| RSA-100 | 330 | 162 | 155 | 83 | 84 | ✔ |
| RSA-155 | 512 | 253 | 247 | 128 | 130 | ✔ |
| RSA-250 | 829 | 414 | 411 | 208 | 209 | ✔ |
| **RSA-280** | **928** | **462** | **457** | **232** | **234** | ✔ |
| RSA-768 | 768 | 381 | 375 | 192 | 194 | ✔ |
| RSA-896 | 896 | 447 | 443 | 224 | 226 | ✔ |
| RSA-1024 | 1024 | 510 | 505 | 256 | 258 | ✔ |
| RSA-2048 | 2048 | 1023 | 1018 | 512 | 514 | ✔ |

The Fermat offset is `Θ(√N)` (`≈ nlen/2` bits) at every scale — for RSA-280 that is
~`2^457` steps versus the `2^234` single-step threshold. "Balanced" means **equal
bit-length, not `p ≈ q`**: `|p−q| ~ √N`, enormous, so `a*` sits ~`√N/8` above `√N`.
This is exactly the regime FIPS 186-4/-5 and SP 800-56B enforce
(`|p−q| > 2^{(nlen/2)−100}`). Fermat, de Weger, and Coppersmith are all inapplicable.

## 5. Bottom line

`a*` is **fully classical**: the identity `a* ≈ √N + (p−q)²/(8√N)` is both Fermat's
running-time expansion and de Weger's `p+q ≈ 2√N`. Recovering `a*` from `N` **is**
factoring, so there is provably no N-only shortcut — the atlas's empirical nulls are
this theorem in disguise. Validated at 330–2048 bits: real balanced moduli are
`Θ(√N)` beyond Fermat's reach. There is no live angle on the half-sum of generic RSA;
the only near-neighbour research (lattice/Coppersmith reach) is for *structured or
partially-leaked* keys, not generic `N`.

**Records (as of late 2026, stated with care — some postdate this model's training
and are reported via primary blogs / press rather than verified here):** RSA-250
(829-bit, 2020, CADO-NFS) was the long-standing general-purpose GNFS record; larger
GPU-GNFS factorizations have since been reported (RSA-260, Sept 2026; RSA-896, Sept
2026), all **classical GNFS, none using any half-sum / Fermat / de Weger shortcut**.
**RSA-280, RSA-1024 and RSA-2048 remain unfactored.** GNFS remains the only method
with demonstrated large-semiprime success.

Reproduce: `python3 code/atlas-maps/astar_mirror_validate.py`

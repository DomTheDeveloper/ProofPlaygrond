# Independent check of the RSA-1024 sieve study's claims

Reproduced by [`code/atlas-maps/rsa1024_astar_claims.py`](../../code/atlas-maps/rsa1024_astar_claims.py).
The study's load-bearing results are **nulls that confirm the barrier**; they hold.

## 1. Exact midpoint-offset identity ✓

`M − √N = (p−q)² / (4(M+√N))`, `M = (p+q)/2`. The integer content
`M² − N = ((p−q)/2)²` is exact on 3,000 random pairs. This **refines** the earlier
`a* − √N ≈ (p−q)²/(8√N)` (that is the `M+√N ≈ 2√N` approximation). The distance to
`√N` grows **quadratically** in the gap — the reason every balanced key is far
beyond Fermat's reach ([`../sieve-barriers/ASTAR-DEEP-DIVE.md`](../../papers/sieve-barriers/ASTAR-DEEP-DIVE.md)).

## 2. Symmetric-form redundancy ✓ (a null)

Of the 26 constant-floor expressions (45 with pairings), the distinct quadratic
forms include **6 symmetric** ones (`A(p²+q²)+BN`, invariant under `p↔q`). At a
candidate midpoint `x`, such a form is `A(4x²−2N)+BN` — a function of `x²−N`
*only*. So it cannot refine the Fermat square test (`x²−N ∈ QR`): across
symmetric forms × 17 moduli, the forms removed **zero** additional candidates.
This confirms the study's finding and matches the FOUND-TWO correction — these
forms repeat information the solver already has.

## 3. The "both primes start with binary 11" pattern ✓ (with the honest caveat)

On the narrower ratio range `1 < p/q < 4/3` (both primes prefix-`11`), the
constant-floor certifier admits **more** expressions and **higher** constant
floors than on the broad `1 < p/q < 2`:

| coefficient sweep | broad `(1,2)` max floor | prefix-11 `(1,4/3)` max floor |
|---|---:|---:|
| ±16 | 30 | 43 |
| ±32 | 46 | 87 |
| ±64 | 78 | 154 |

The direction is robust — prefix-11 allows **~2× higher** constant floors (the
exact multiplier depends on the expression family swept; the study reports a
larger ratio from a wider family). **Caveat:** "both primes start with 11" is
*factor* information, not N-only. Using it to narrow the midpoint interval means
guessing the top bits of `p, q` — the Coppersmith / de-Weger known-high-bits
regime — which costs `2^j` for `j` guessed bits. No free lunch; it is a
conditional narrowing, not an N-only locator.

## 4. The 8-vs-12 surviving-class feature does not locate the midpoint ✓ (a null)

Whether a key has 8 or 12 surviving midpoint classes mod 144 carries **no**
predictive signal for the midpoint's location: correlation `r = −0.05` over 512
keys, and mean location error `18.68% → 18.67%` with the feature added (the study
saw `17.28% → 17.40%`; same conclusion). Consistent with `a* ⟺ factoring`: no
cheap N-only feature localizes the half-sum.

## Bottom line

Every checkable claim reproduces. The study's own conclusion stands and is the
honest one: **keep the mod-144 sieve where a plain Fermat scan is already in use**
(it processes the same survivors faster), **deprioritize symmetric quadratic
residue forms** (provably redundant), and the only place the sieve "solved" more
was where the witness was **already nearby** (small planted gap) — i.e. faster
processing of a reachable region, not a new way to find a productive interval from
`N`. That target remains exactly where the atlas's other nulls leave it.

# "Found 2": verification of the three catalogue claims

Machine-checked by [`code/atlas-maps/found_two_verify.py`](../../code/atlas-maps/found_two_verify.py).
Verdict: **claim 1 fully holds and is the real gain; claim 2 holds except one
sub-claim, which is wrong *in the claim's favour* (the formula is strictly
sharper); claim 3 fully holds.** Claims 2–3 substantially overlap existing
power-sum-fibers results.

## Claim 1 — the squared-distance "2", and the constant-floor search ✓

With `s=p+q`, `M=(p+q)/2`, `u=(p−q)/2`, the catalogue's squared-distance operation
on the ordered coordinates `(q, s, M, u)` is `(q−s)² + (M−u)²`. Since `q−s = −p`
and `M−u = q`, this is **exactly `p²+q²`**, so

```
floor( ((q−s)²+(M−u)²) / N ) = floor( (p²+q²)/(pq) ) = floor(r + 1/r) = 2   for 1 < r=p/q < 2.
```

Verified on all **340,302** admissible (both-odd) prime pairs with `p < 10000`.

**The discovery tool.** For coordinates linear in `p,q`, every squared-distance
numerator is a binary quadratic form `A p² + B pq + C q²`, so dividing by `N=pq`
leaves the **one-variable** `f(r) = A r + B + C/r`. Its floor is a provable constant
whenever the image over the open interval `1<r<2` lies in a single integer band
(check `r→1⁺`, `r→2⁻`, and the interior critical point `r*=√(C/A)`, respecting the
open endpoints). Over the six-coordinate catalogue `{p, q, s, p−q, M, u}`:

| | selections | constant floor | floor = 2 |
|---|---:|---:|---:|
| natural (dictionary) pairing | 15 | **9** | **1** (the missing 2) |
| all three pairings | 45 | **26** | **3** |

The analytic certifier **agrees with the prime-pair scan on all 45** expressions.
This turns identity discovery into an exact one-variable calculation — the strongest
practical gain in the message, and now wired into the atlas as the
`constant-floor search` pattern.

## Claim 2 — the gap sieve modulo 576 ✓ (one correction)

- `p² + q² − 2N = (p−q)²` — exact. ✓
- `(p−q)² ≡ (N−1)² (mod 576)` for primes `≥ 5`, and **576 is exactly the largest
  fixed modulus** (the gcd of `(N−1)²−(p−q)²` over the domain is 576). ✓ This is the
  degree-2 face of the paper's `(N+1)²−S² = (N−1)²−G² = (p²−1)(q²−1) ≡ 0 (mod 576)`,
  which the paper already **sharpens** to `M₂(N) = 576·2^[N mod 8 ∈ {3,5}]` (=1152).
- Midpoint filter `M² ≡ ((N+1)/2)² (mod 144)`, with **8 or 12** of the 144 classes
  surviving. ✓

**Correction.** The message says this midpoint set is *identical* to the generic
"`M²−N` is a square mod 144" wheel and so "removes zero additional candidates." It is
**not identical** — it is a **strict subset** (e.g. `N ≡ 3 (mod 288)`: 8 survivors vs
24 for the generic wheel; `M ∈ {10,14,22,…}` pass the wheel but fail the formula).
The formula pins `M²−N` to the *single* square `((N−1)/2)²`, so it is a **strictly
stronger** sieve. The true midpoint always passes it (it follows from the 576
identity), so this is a correction *in the claim's favour*: the 576-derived midpoint
test beats the generic mod-144 square wheel, it does not merely duplicate it.

## Claim 3 — the exact power-sum residue count ✓

For an odd prime `ℓ ∤ N`, the number of residues the hidden `T = p²+q²` can occupy is

```
( |Q| + 1_{N∈Q} + 1_{−N∈Q} ) / 2 ,   Q = nonzero squares mod ℓ,
```

because `T = y + N²/y` with `y = p² ∈ Q`, a 2-to-1 map whose fixed points are the
`y = ±N` that lie in `Q`. **Verified against brute force on all 4,180 unit product
residues across the 45 odd primes below 200.** Consequences, both confirmed:

- **mod-5 crossing:** `N ≡ 2,3 (mod 5)` forces the single value `T ≡ 0`; `N ≡ 1,4`
  allow two. This is the earlier mod-5 result, now explained exactly.
- **No prime `ℓ ≥ 7` forces a single value** of `T` from the product residue alone —
  settling how far that trick generalizes. The formula lets the atlas rank candidate
  sieve primes with no training data.

## Bottom line

All three are real. Claim 1's constant-floor search is a genuine new tool (and the
`floor(p²+q²/N)=2` identity is the clean example). Claims 2–3 are correct and connect
to — and in the midpoint case are *subsumed and sharpened by* — the existing
power-sum-fibers paper. The one factual slip (midpoint sets "identical") is corrected
here: the formula is the stronger sieve. As with the rest of the atlas, none of this
crosses a cost barrier: every item is a constant-floor identity or a fixed-modulus
congruence/count, exposing no factor from `N` in sub-exponential time.

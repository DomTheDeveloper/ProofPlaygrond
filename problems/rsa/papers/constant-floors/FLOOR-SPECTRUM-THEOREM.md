# A general constant-floor spectrum theorem

Generalizing the `16 d(d+1)` prefix rule. Verified exactly by
[`code/atlas-maps/floor_spectrum.py`](../../code/atlas-maps/floor_spectrum.py).

## The theorem

> **General ratio-bound floor spectrum.** Let `N = p·q` with a known ratio bound
> `r = p/q ∈ (ρ, 1/ρ)`, `0 < ρ < 1`. In the scaled sum-square family
> `{ k·(p+q)²/N : k ∈ ℤ⁺ }`, the maximum value whose floor is **constant** across
> the whole branch is
>
> ```
> max constant floor  =  4 · ⌊ ρ / (1−ρ)² ⌋.
> ```

**Proof.** `(p+q)²/N = r + 1/r + 2`, and on `r ∈ (ρ, 1/ρ)` the symmetric quantity
`r + 1/r` ranges over `[2, ρ + 1/ρ)`, an interval of width
`w = ρ + 1/ρ − 2 = (1−ρ)²/ρ`. Thus `k·(p+q)²/N ∈ [4k, 4k + k·w)`, whose floor is a
single constant iff `k·w ≤ 1`, i.e. `k ≤ 1/w = ρ/(1−ρ)²`. The largest such floor
is `4·k_max = 4⌊ρ/(1−ρ)²⌋`. ∎

## It subsumes the prefix rule — base-free

If both primes share a length-`t` prefix of integer value `d` in **any** base `B`
(so `p, q ∈ [d·Bˢ, (d+1)·Bˢ)`), then `r ∈ (d/(d+1), (d+1)/d)`, i.e. `ρ = d/(d+1)`,
and `ρ/(1−ρ)² = d(d+1)` exactly. So

```
max constant floor  =  4 d(d+1).
```

Verified: `d = 1..7 → 8, 24, 48, 80, 120, 168, 224`. The reported `16 d(d+1)`
(`32, 96, 192, …, 896`) is the **same law** with the `4×`-scaled base form
`(p+q)² ↦ 4M²`. The base `B` cancels — the spectrum depends only on the shared
*value* `d`, not the radix. General `ρ` checks: `0.5→8, 0.6→12, 0.7→28, 0.75→48,
0.9→360, 0.95→1520`, all `= 4⌊ρ/(1−ρ)²⌋`.

Extensions in the same family: asymmetric weighted forms `k·(αp+βq)²/N` widen the
set of achievable constant floors but obey the same `(1−ρ)^{-2}` growth; and the
spectrum of distinct constant floors below the maximum is `{4k + c : k ≤ k_max}`
for the small symmetric offsets `c`.

## Why it gives no factoring advantage (the honest part)

Two independent reasons, both decisive:

1. **A constant floor exposes nothing.** It is a Found-2-type identity — its value
   is the *same integer* for every `(p,q)` on the branch, so it carries zero
   information about the factors (it is literally constant). Cf.
   [`../power-sum-fibers/FOUND-TWO-NOTES.md`](../../main/power-sum-fibers/FOUND-TWO-NOTES.md).
2. **The usable `ρ` is already forced by `N`.** The leading bits of `√N` are
   N-only computable, so the prefix a balanced split shares follows from `N`
   itself (for the real RSA-280, `N/2^928 ≈ 0.79 > 3/4` forces both 464-bit
   factors to start `11`). Applying the prefix theorem with that `ρ` adds nothing
   `N` did not already give. A **tighter** `ρ` than `N` forces means guessing more
   top bits of `p` — the Coppersmith / de-Weger **known-high-bits** regime, at
   cost `2^j` for `j` guessed bits. No free lunch.

So the floor spectrum is a sharp and pretty piece of structure — a clean closed
form for an entire family of residue identities — but it is **factoring-inert**,
exactly like the rest of the atlas. It sharpens *why* residue/prefix tricks repeat
what `N` already fixes; it is not a lever on RSA-280.

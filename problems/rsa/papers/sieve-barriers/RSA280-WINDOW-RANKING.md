# Can N alone tell us which window holds the factor? A decisive experiment

**Question (from the RSA-280 assessment).** The coverage proof says *some* sieve
row contains a recoverable factor; the exact spacing theorem
`D = m·gcd(br²−aN, m)` says how cheaply a *chosen* row can be inspected. The
missing piece is whether a **cheap, public (N-only) rule can choose a *productive*
row unusually early** — a genuine targeting advance — or whether it only lets us
process *empty* rows faster (which the sieve already does). *"A row with zero
candidates is cheap to finish and has zero chance of producing a factor."*

This note runs that experiment on the repository's **real** sawtooth sieve
(`code/atlas-maps/power_fiber_search.py`) and reports a quantified result.

## Setup

For `N = p·q` the **productive half-sum** is `a* = (p+q)/2`: the unique position
with `a*² − N = ((p−q)/2)²` a perfect square. It is always a survivor of the
residue sieve. `decide()` runs an *adaptive* sawtooth (binary search on `x` with
square-test feedback) to reach it — that is the existing ~N^{1/4} method and is
**not** what is in question. We ask instead whether a **static N-only ranking** of
the survivors / windows puts `a*` early.

For each `N` we compute, using only public data, where `a*` falls among the `S`
sieve survivors, under three N-only static orders, and compare the **cost-to-hit**
(fraction of survivors visited before `a*`) to the random baseline `0.5` and to the
adaptive sawtooth. Rank is read off the sieve's prefix ranks in O(1), so no
survivor list is materialized. Inputs are fresh, independent same-bit-band
semiprimes (not designed to be productive).

Reproduce:

```bash
python3 code/atlas-maps/window_rank_experiment.py --bits 26 28 30 32 34 --count 120
```

## Results

120 semiprimes per cohort (fresh, seed 20261201):

| bits | mean S (survivors) | build (ms/N) | ascending cost-to-hit | mean rank u\* | KS from uniform | adaptive sawtooth tests |
|-----:|-------------------:|-------------:|----------------------:|-------------:|----------------:|------------------------:|
| 26 | 3.4 | 2.1 | 0.652 | 0.412 | 0.30 | 1.5 |
| 28 | 10.1 | 6.0 | 0.448 | 0.349 | 0.29 | 4.4 |
| 30 | 31.7 | 19.4 | 0.400 | 0.350 | 0.25 | 15.8 |
| 32 | 151.0 | 110.4 | 0.317 | 0.309 | 0.31 | 45.0 |
| 34 | 574.4 | 394.4 | 0.299 | 0.296 | 0.33 | 251.0 |

## What it says

**1. `a*` is biased toward √N — but it is the Fermat bias, a constant factor.**
The productive half-sum is *not* uniform among survivors: the ascending order
(start at √N and go up) finds it at the ~0.30 percentile, below the random 0.5, and
the normalized rank `u*` settles near 0.30. This is exactly the classical fact that
`a* ≥ √N` with `a*−√N ≈ (p−q)²/(8√N)`, so factors nearer √N (more balanced) are
found sooner — **Fermat's method (1643)**, i.e. the same √N *scale* that the
repository's leakage search and slope miner already flagged as the only N-only
signal. The improvement is a **constant factor (~1.6×) over random**, and the
fraction *stops falling* (0.65 → 0.45 → 0.40 → 0.32 → 0.30); it does not head to 0.
The absolute cost is `~0.30·S`, still **Θ(S)**.

**2. The survivor count — and the cost to even build the windows — grows like √N.**
`S` rises ~3–5× every 2 bits (≈ `N^{1/2}·density`), and the time to *construct* the
survivor structure tracks it (2 → 6 → 19 → 110 → 394 ms). Past ~34 bits the sieve
structure cannot be materialized at all in-container. **This build ceiling is the
concrete face of the `N^{1/5−o(1)}` lower bound** in
[`ROUTE-PAST-ONE-FIFTH.md`](ROUTE-PAST-ONE-FIFTH.md): completing the row records is
itself super-polynomial, so there is nothing cheap to *rank*. A static N-only rule
can only **reorder an exponentially large survivor set** (saving a constant factor),
never shrink it.

**3. No cheap N-only ranking changes the asymptotics.** The sieve already skips
empty windows (prefix ranks jump over empty blocks), which is the only density win
available; among the non-empty survivors, `P(a* in a block)` is proportional to the
block's survivor count, so ranking blocks by density gives no per-candidate
targeting. The real speed is the **adaptive** sawtooth, not any static pre-ranking.

## RSA-280

The repository's own per-target record confirms the mechanism. For RSA-280 the
challenge solver logged **33,554,432 = 2²⁵ sum positions, 5,961 candidate checks,
status `unknown`** (zero factors) — figures that match the assessment exactly
([`artifacts/challenge-solver/summary.csv`](../../artifacts/challenge-solver/summary.csv)).
The sieve pruned 2²⁵ positions to ~6·10³ checks (density ~1.8·10⁻⁴, consistent with
the table). It found nothing because for a 928-bit `N` the productive half-sum
`a* = (p+q)/2` lies a distance `a*−√N ≈ (p−q)²/(8√N) = Θ(√N) ~ 2⁴⁵⁷` above √N (the
Fermat offset; see [`ASTAR-DEEP-DIVE.md`](ASTAR-DEEP-DIVE.md)), whereas the budgeted
window spans only 2²⁵ positions near √N — an **exponentially tiny slice** of where
`a*` lives. The Fermat √N-bias is real but places `a*` at a constant *fraction* of a
window that is itself astronomically far from containing it; no public ranking of a
bounded near-√N window reaches it.

## Bottom line

The decisive experiment the assessment asked for returns a **quantified null** on
the one thing that would change the outlook: there is no cheap N-only rule that
locates the factor-bearing window early enough to beat the exponential survivor /
build cost. The only N-only signal is the √N (Fermat) scale, which is a constant
factor and is already fully exploited by the adaptive sawtooth — matching the
leakage/slope-miner null and the `N^{1/5}` building bound.

This does not diminish the genuine contributions the assessment identifies — the
binary missing-digits NP/#P-completeness, the explicit-HH `N^{1/5−o(1)}` lower
bound, the power-sum-fiber square-test equivalence, and the exact spacing formula —
but it closes the specific "rank windows from N" lead as an asymptotic route.
**For literally factoring RSA-280, GNFS remains the only method with demonstrated
nearby-scale success** (RSA-250, 829-bit, 2020, was the long-standing GNFS record;
larger GPU-GNFS results have since been reported in 2026 — all classical GNFS, none
using any half-sum shortcut; RSA-280 remains unfactored). The original research's best remaining frontier is the one still
genuinely open: the **compressed / poly-size covering-row coverage proof**, not a
public window-ranking rule.

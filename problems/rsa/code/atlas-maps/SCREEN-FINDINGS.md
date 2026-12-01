# Screening the atlas for a real solve(x) improvement — findings

Applying the constant-floors paper's own methodology (papers/constant-floors/) as a
runnable screen (`heuristic_screen.py`, `screen_atlas.py`) across the equation atlas,
then acting on what survived. Two honest outcomes.

## (A) No backdoor among the real-valued atlas equations

Every normalized sum of squared rational linear forms in `(p,q)` reduces to
`f(r)=Ar+B+C/r`, `r=p/q`. Screened over the whole small-coefficient family and the
six-coordinate catalogue — **3,320 equations**:

| Verdict | Count |
| --- | ---: |
| drop: constant floor (same on both sides of every cut) | 97 |
| drop: algebraic duplicate of a kept `(A,B,C)` | 2,423 |
| drop: varies with `r`, so needs `p,q` (not computable from `N`) | 800 |
| **worth timing (new N-only predictor)** | **0** |

So no member of this family is a new quantity computable from `N` that discriminates
the factor — a real-valued atlas equation is either a **constant** (useless as a
higher/lower predictor, by the 0-through-32 theorem) or it **needs the factors**. This
mechanically reproduces the paper's "it shows no backdoor."

## (B) The one filter worth timing: the from-N Fermat-midpoint QR wheel

The screen certifies exactly one actionable, N-only filter: a midpoint `m` can be a
Fermat midpoint only if `m^2 - N` is a quadratic residue modulo each small prime
(constant-floors Section 5, the local-image constraint). Built as `fermat_wheel.py`
(wheel `W = 2^4·3^2·5·7·11·13 = 720720`), **measured**:

- survivor fraction ≈ **0.4%** of midpoints → **~250× fewer** square-root tests;
- stepping directly between survivors → **~30× wall-clock** speedup over an unfiltered
  scan of the same window (the paper left wall-clock unmeasured);
- **sound**: the true midpoint of any semiprime is always a survivor (`m^2-N` is an
  exact square, hence a QR everywhere), so the wheel never discards a real factor
  (`check_fermat_wheel.py`).

**Honest placement (the screen's Q2).** This is *redundant* with `missing_sum`'s
existing sum sieve over primes 3..97 — against that stage it eliminates nothing. But
`fermat_prefix` and the `dyadic_midpoint` scans are **unfiltered**, so against them it
removes real candidates. It is therefore wired into `solve(x)` as a **new stage after
the Fermat prefix** (`factor_portfolio` option `fermat_wheel_candidates`; 0 by default
so the wheel-mask cost is not paid on every call, `20,000,000` in strong mode). It
catches moderately-close pairs whose midpoint sits beyond the short `fermat_prefix`
window but inside the wheeled scan — verified end-to-end.

It remains a **candidate-count reduction, not a complexity change**: a balanced
semiprime's Fermat search is still exponentially long, and the wheel does not change
that. No RSA factor, no backdoor.

## codes/ conclusions and the new N-only note

Added a reproducible, **N-only** `fermat_wheel` observation to every challenge in
`codes/` (via `build_codes.py`): the mod-144 survivor count and the mod-720720
survivor fraction — a from-`N` measure of how prunable each challenge's Fermat search
is. Representative values:

- **RSA-100:** 8 survivors mod 144, fraction `0.00350` → ~286× square-test reduction.
- **RSA-2048:** 12 survivors mod 144, fraction `0.00300` → ~334× square-test reduction.

Conclusion for the code bank: the per-challenge wheel fraction is a legitimate public
feature (computable before `p,q`), but it only rescales the Fermat search's cost by a
constant; it narrows candidates, it does not locate the factor. Consistent with Rule 2
(open codes carry only `N`-computable observations) and with the paper's scope.

Artifacts: `heuristic_screen.py`, `screen_atlas.py`, `fermat_wheel.py`,
`check_heuristic_screen.py`, `check_fermat_wheel.py`; the `fermat_wheel` field in
`codes/*_notes.json`; the wheeled stage in `factor_portfolio.factor_integer`.

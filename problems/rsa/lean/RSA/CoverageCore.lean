import Mathlib

/-!
# Coverage core: a true weighted-sum witness decodes to the factors

This file formalises the algebraic CORE of the Harvey–Hittmeir decoder used by
the covering search (`hh_coverage.py`, `hh_cover_solver.py`): if `u = a·q + b·p`
is the weighted sum of the true factors of `N = p·q`, its discriminant is the
perfect square `(a·q − b·p)^2`, and `a·q, b·p` are the two roots of
`X^2 − u·X + a·b·N`.  Hence a true witness, once it lies in a row's window,
decodes back to `(p, q)` by the exact square/parity/product checks the code runs.

SCOPE (read carefully).
* This is the FULL-FAMILY "witness decodes" core.  That the full covering family
  (all ~`N^κ` rows of Algorithm 4.3 of Harvey–Hittmeir, `hh2021`) reaches every
  factor in the processed range is their coverage theorem, cited there; this file
  only formalises the decoder identity the recovery rests on.
* It does **not** assert that a COMPRESSED or poly-size row family reaches every
  witness.  That statement is open and would contradict the one-fifth
  representation barrier (`actual-row-barrier.tex`); it is deliberately not
  claimed here.  See `papers/sieve-barriers/ROUTE-PAST-ONE-FIFTH.md`.

VERIFICATION STATUS.  This repository's container has no Lean toolchain, so this
file is **not machine-checked here**.  The two theorems are elementary ring
identities (closed by `ring` after substituting `N = p·q`), and both — together
with the full decoder — are verified numerically by
`code/atlas-maps/check_coverage_core.py` (200000 discriminant checks, 200000 root
checks, 26334 decoder recoveries, all passing).  To machine-check, build with
`leanprover/lean4:v4.35.0` + Mathlib via `lake build`.
-/

namespace RSA.CoverageCore

/-- The discriminant of a true weighted-sum witness is a perfect square:
`(a·q + b·p)^2 − 4·a·b·N = (a·q − b·p)^2` when `N = p·q`. -/
theorem weighted_discriminant (N a b p q : ℤ) (hN : N = p * q) :
    (a * q + b * p) ^ 2 - 4 * (a * b * N) = (a * q - b * p) ^ 2 := by
  subst hN; ring

/-- `a·q` and `b·p` are exactly the roots of `X^2 − u·X + a·b·N` for the true
witness `u = a·q + b·p` (so the quadratic solved by the decoder returns them). -/
theorem weighted_factorisation (N a b p q X : ℤ) (hN : N = p * q) :
    (X - a * q) * (X - b * p) = X ^ 2 - (a * q + b * p) * X + a * b * N := by
  subst hN; ring

/-- Degenerate axis case `a = 0`: the witness collapses to `u = b·p`, exposing a
factor directly (the band the barrier's obstruction lives in). -/
theorem axis_witness (N b p q : ℤ) (hN : N = p * q) :
    (0 : ℤ) * q + b * p = b * p := by
  ring

end RSA.CoverageCore

# Power-sum fibers: the integer polynomial identities behind degree saturation

[Paper](../../../papers/power-sum-fibers/paper.pdf) · [LaTeX](../../../papers/power-sum-fibers/paper.tex) · [Residue rows](../../../artifacts/power-sum-fibers/quadratic-residues.csv) · [Costed holdouts](../../../artifacts/power-sum-fibers/)

The formal development uses Lean 4.35.0 and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Build from this directory with Elan and Lake. The optional mathlib cache reduces the first build time.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
~~~

## What this checks

*What Survives the Product?* studies the forced power-sum congruences of a semiprime
`N = p*q` with factor sum `s = p + q`. The degree-`k` test reads

  `D_k = p^k + q^k` (the paper's `D_k(s, N)`),

and the saturation theorems turn on three identities the paper states as *integer
polynomial identities*. This module proves them in the faithful two-root form — the
two roots are the actual prime factors — over an arbitrary commutative ring, and records
the 2-adic consequence that drives *Saturation at two*. Every public declaration is
audited in [`Audit.lean`](Audit.lean); the proofs introduce no `Classical.choice`.

## Claim register

| Subject | File and declaration names | Scope |
|---|---|---|
| Degree meaning and endpoints | [`PowerSumFibers`](PowerSumFibers.lean), `powerSum`, `forced`, `powerSum_zero`, `powerSum_one` | `D_0 = 2`, `D_1 = p+q` over any commutative ring |
| Newton recurrence | `powerSum_rec`: `D_{k+2} = (p+q)·D_{k+1} − (p·q)·D_k` | The recurrence the power-sum test is evaluated by, any commutative ring |
| Doubling | `powerSum_double`: `D_{2k} = D_k^2 − 2·N^k` | Any commutative ring |
| Fiber factorization | `forced_double`: `D_{2k} − C_{2k} = (D_k − C_k)(D_k + C_k)` with `C_k = 1 + N^k` | The integer polynomial identity of *Saturation at two*, any commutative ring |
| Composition / multiplicativity | `powerSum_comp`: `D_{u·v}(s,N) = D_v(D_u(s,N), N^u)`, with `powerSum_comp_args` identifying the arguments as `D_u` and `N^u` | The engine of saturation at an odd prime: every degree test lifts degrees `1` and `ℓ−1`, any commutative ring |
| Valuation doubling | `valuation_doubles`: `2^a ∣ (D_k − C_k)` and `4 ∣ (D_k + C_k)` imply `2^{a+2} ∣ (D_{2k} − C_{2k})` | Over the integers; the checked form of "doubling increases the guaranteed valuation by two" |
| Iterated saturation at two | `valuation_iterated`: `2^a ∣ F_k` and `4 ∣ (D_{2^i k} + C_{2^i k})` for every `i < m` imply `2^{a+2m} ∣ F_{2^m k}` | Over the integers; the whole degree-`2^m k` family at two is fixed by the levels up to `m` |

The identities are stated with the roots `p, q` present because that is the setting of
the result: the two roots are the prime factors of the public modulus. Substituting
`s = p + q`, `N = p·q` recovers the paper's `D_k(s, N)` exactly. The module proves the
symbolic backbone of the saturation argument only; the local exponents `E_ℓ(k, N)` of
Theorem 1, the quadratic-residue screen of Theorem 2, and the `N = 3649` holdout live in
the paper and its [artifacts](../../../artifacts/power-sum-fibers/).

A complete [declaration index](declarations.tsv) gives source lines and kinds. Independent
build details are in [verification.json](verification.json).

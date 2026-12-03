# Dyadic valuation extension: development status

By **Dom the Developer**.

**Verification status: incomplete.** This follow-up preserves eight new modules
containing **53 public theorem statements with complete proof bodies**. Four
core modules, containing **28 new theorems**, passed individual Lean compilation
with zero warnings before the execution environment became unavailable.
The expanded fresh build and exhaustive axiom audit remain pending.

The proposed complete package contains **126 public theorem statements in
16 mathematical modules**. That is a source count, not a completed expanded
verification count. The earlier **73-theorem / 130-constant** baseline receipts
are preserved unchanged.

## Results accepted in individual compilation

For odd natural `N`, the state space is the units of `ZMod (2^k)`, and the
actual transition is

\[
T_N(x)=2+Nx^{-1},\qquad h_N(x)=N+1-(x-1)^2.
\]

The new valuation is genuinely arithmetic. For the canonical natural
representative `z.val`,

\[
\nu_k(z)=
\begin{cases}
k,&z=0,\\
\min(k,v_2(z.\mathrm{val})),&z\ne0.
\end{cases}
\]

Here `v₂` is Mathlib's `padicValNat 2`. For every `j ≤ k`, the proof identifies
`j ≤ ν_k(z)` with both divisibility of the representative by `2^j` and vanishing
after reduction modulo `2^j`. The scalar annihilator is therefore exactly

\[
nz=0\quad\Longleftrightarrow\quad2^{k-\nu_k(z)}\mid n.
\]

This supplies the scalar hypotheses in the earlier period theorem and proves

\[
\boxed{\operatorname{minimalPeriod}(T_N,x)=2^{k-\nu_k(h_N(x))}.}
\]

No period or scalar-annihilation witness is assumed. The ambient assumptions
remain odd `N` and a unit state. The complete return criterion holds at every
natural time:

\[
\boxed{T_N^n(x)=x
\quad\Longleftrightarrow\quad
2^{k-\nu_k(h_N(x))}\mid n
\quad\Longleftrightarrow\quad
nh_N(x)=0.}
\]

The statements include `n=0`, zero signature, fixed points, and `k=0`.

The reduction module proves that lowering precision commutes with the actual
step and every iterate. Combining this with the return criterion and the
earlier isometry gives, for arbitrary natural indices `m,n` and `j ≤ k`,

\[
\boxed{
T_N^m(x)\equiv T_N^n(x)\pmod{2^j}
\quad\Longleftrightarrow\quad
(m-n)h_N(x)\equiv0\pmod{2^j}.
}
\]

The index difference is taken in the modular ring, so both index orders and
equal indices are covered.

## Complete proof drafts awaiting the combined checker pass

The remaining source files contain the stronger arithmetic distance law and
the full-period classification. Their current whole-module verification is
pending.

The valuation algebra proves the intended product law

\[
\nu_k(ab)=\min(k,\nu_k(a)+\nu_k(b)).
\]

Its three theorem bodies elaborated in an earlier source version, which
reported one deprecated-name warning. The suggested alias replacement was
made; replay of the current source was interrupted. The index-valuation
module then derives

\[
\boxed{
\nu_k(T_N^m(x)-T_N^n(x))
=
\min\!\left(k,\nu_k(m-n)+\nu_k(h_N(x))\right).
}
\]

This main statement has no ordering or distinctness assumption. Its separate
ordinary-natural-valuation corollary assumes `m<n` and uses `v₂(n-m)`, avoiding
Mathlib's default value for `padicValNat 2 0`. Independent mathematical review
found no scope or edge-case defect; Lean acceptance of the wrapper module is
still required.

The full-cycle source first proves that the unit state space has
`2^(k-1)` elements, including the singleton spaces at `k=0,1`, and that for
`k≥2` every signature is congruent to `N+1` modulo four. Those six initial
helper theorems passed in the earlier, smaller source version.

The additional full-cycle proofs target the following conclusions:

- If `N ≡ 1 (mod 4)`, every state has period `2^(k-1)`.
- Iteration indices in `Fin (2^(k-1))` enumerate the units bijectively.
- Every unit is reached from any starting unit before the first return.
- If `k≥2` and `N ≡ 3 (mod 4)`, every minimal period divides `2^(k-2)`.
- For `k≥2`, a state has the full state-space period exactly when
  `N ≡ 1 (mod 4)`.

The period and transitivity statements include widths zero and one where
appropriate. The strict parameter classification explicitly requires
`k≥2`. The entire current full-cycle and period-bounds files require replay.

These statements describe this specified modular walk. A long orbit does
not supply a general lower bound for factoring algorithms.

## Per-module verification boundary

| New module | Public theorem statements | Recorded development status |
| --- | ---: | --- |
| [DyadicValuationPeriod](DyadicValuationPeriod.lean) | 8 | Whole file passed; zero warnings; exact pre-outage source hash recovered |
| [DyadicAllReturns](DyadicAllReturns.lean) | 2 | Whole file passed; zero warnings; exact pre-outage source hash recovered |
| [DyadicOrbitReduction](DyadicOrbitReduction.lean) | 11 | Whole file passed; zero warnings; 11 named axiom checks passed |
| [DyadicIndexDistance](DyadicIndexDistance.lean) | 7 | Whole file passed; zero warnings; one later comment-only clarification |
| [DyadicValuationAlgebra](DyadicValuationAlgebra.lean) | 3 | Earlier version passed with one deprecation warning; current alias correction needs replay |
| [DyadicIndexValuation](DyadicIndexValuation.lean) | 3 | Complete source and independent mathematical review; no successful compilation recorded |
| [DyadicFullCycle](DyadicFullCycle.lean) | 13 | First six helpers passed in an earlier version; current whole file timed out |
| [DyadicPeriodBounds](DyadicPeriodBounds.lean) | 6 | Complete source and independent static review; current whole file has no successful compilation |

A named axiom check is not an exhaustive module audit. No expanded audit count
is claimed. The four core files' original compiled sources were recovered
against their recorded SHA-256 values; the index file's sole later change
clarifies a docstring.

Two further sources match the hashes recorded during independent review.
The full-cycle source was recovered from a complete successful source-read
output, and the period-bounds source from the exact applied patches; neither
had an independently recorded pre-outage hash. Three comments in the bounds
file were then clarified to distinguish minimal periods from arbitrary return
times. No proof code changed, and no missing proof was invented
during recovery.

See the [machine-readable development status](verification/2026-12-02-dyadic-extension/status.json)
for source identities and verification boundaries. That file records partial
development evidence; a completed expanded verification receipt is still
absent.

## Finish verification

Use the pinned Lean 4.35.0 compiler at commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

From this project directory, run:

~~~sh
python verify.py \
  --lean /path/to/lean \
  --mathlib /path/to/prepared/mathlib \
  --output-dir verification/2026-12-02-dyadic-extension
~~~

The updated driver checks that every mathematical source appears exactly
once in the aggregate and that the exhaustive audit selects the same modules.
It compiles sources into a new temporary directory and writes a success
receipt only after all modules and the terminal axiom audit pass. The new
output-directory option preserves the historical baseline receipts.

The driver changes themselves require execution after workspace restoration.
Temporary object-cache experiments are not part of this published verifier.
Prepared Mathlib objects are reused; the script does not independently rebuild
Mathlib.

## Paths forward

1. Restore execution access, compile the complete expanded source set, and run
   the exhaustive axiom audit before treating this draft as fully verified.
2. Count the signature valuation strata for `N ≡ 3 (mod 4)`, then use the
   exact period formula to count all shorter cycles.
3. Refine the walk and affine recurrences into executable code with a charged
   bit-operation model, and address a uniform factor-revealing selector using
   the full input. These search and complexity obligations remain open.

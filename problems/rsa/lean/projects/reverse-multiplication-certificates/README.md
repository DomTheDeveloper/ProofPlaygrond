# Exact recurrences, modular dynamics, and signature bounds

By **Dom the Developer**.

## Dyadic valuation extension: verification pending

This draft adds eight modules containing **53 public theorem statements with
complete proof bodies**, for a proposed package total of **126**. Four new
core modules containing **28 theorems** passed individual compilation before
the execution environment became unavailable. The expanded build and exhaustive
axiom audit are pending.

The [dyadic extension report](DYADIC-PROGRESS.md) gives the arithmetic period
formula, all-time return criterion, two-index congruence law, remaining proof
drafts, and exact verification boundaries. The existing receipts below record
the original eight-module bundle.

## Verified baseline

The original eight-module bundle adds **73 public theorems**. Its recorded
fresh isolated compilation of the original sources and both local dependencies
passed with **zero warnings**.
The terminal audit checked **130 theorem constants**, including generated and
private helpers, with only `propext`, `Classical.choice`, and `Quot.sound` as
axiom dependencies. See the [receipt](verification/receipt.json) and
[complete compiler output](verification/compiler.log).

| Module | Public theorems | Main result |
| --- | ---: | --- |
| [AffineScanRecurrence](AffineScanRecurrence.lean) | 16 | Every finite row prefix, cumulative wraps, and an exact quadratic product formula |
| [TranslatedIsometry](TranslatedIsometry.lean) | 5 | Divisibility and dyadic difference strata are preserved on unit inputs |
| [DyadicOrbitIsometry](DyadicOrbitIsometry.lean) | 19 | Actual modular permutation, explicit inverse, and congruence invariance through every finite iterate |
| [DyadicMatrixBridge](DyadicMatrixBridge.lean) | 11 | Actual iterates represented by matrix powers; exact dyadic displacement with a proved unit denominator |
| [DyadicReturnCriterion](DyadicReturnCriterion.lean) | 1 | Exact return criterion for every dyadic time, after cancelling both unit factors |
| [DyadicReturnTimes](DyadicReturnTimes.lean) | 2 | Least period and all return times from the first scalar annihilation exponent |
| [SignatureLists](SignatureLists.lean) | 13 | Exact candidate-list bound with existential attainment; finite-summary capacity |
| [KernelResidueCertificate](KernelResidueCertificate.lean) | 6 | Algebraic bit exclusion and its full residue-class generalization |

The existing `reverse-route-speed/AffineScan.lean` and
`main/known-n-reversibility/lean/KnownNReversibility.lean` are imported unchanged.
Their historical verification records are preserved.

## Exact arithmetic through every finite row prefix

The integer parameters satisfy `M > 0`, `0 ≤ B < M`, and `0 ≤ v₀ < M`.
The state records residue `v`, operands `q,p`, product `F`, uncorrected first-difference accumulator `D`,
and correction `C`. The simultaneous invariant is

$$
p=b+Mv,\qquad F=qp,\qquad D=Mp+MBq+M^2B,\qquad C=M^2(q+M).
$$

For the binary wrap decision `e`, one step updates the product by
`F' = F + D - eC`. `advanceRow_invariant` proves all six state meanings are
preserved; `iterateRow_invariant` extends this to every natural step count.
Writing `Eₙ` for accumulated wrap decisions gives

$$
v_n=(v_0+nB)\bmod M,\qquad
E_n=\left\lfloor\frac{v_0+nB}{M}\right\rfloor,\qquad 0\le E_n\le n,
$$
$$
q_n=q_0+nM,\qquad p_n=p_0+nMB-E_nM^2,
$$
$$
F_n=F_0+nD_0+n(n-1)M^2B-E_nM^2(q_0+nM).
$$

The no-wrap hypothesis `v₀+nB<M` removes the correction term. These are
induction proofs for arbitrary finite prefixes, including zero steps. Their
input is an already supplied affine row. Choosing a factor-containing row,
verifying the separate Python implementation, and charging its operations
remain separate tasks.

## The actual reversible modular map

For every width `k`, the state space is `(ZMod (2^k))ˣ`. For unit parameter `N`,
the map and its inverse are

$$
T_N(x)=2+Nx^{-1},\qquad T_N^{-1}(y)=N(y-2)^{-1}.
$$

Closure and both inverse identities are proved. `stepEquiv` packages the map
as a permutation. For every `j ≤ k` and every step count `n`,
`iterate_lower_eq_iff` proves

$$
T_N^n(x)\equiv T_N^n(y)\pmod{2^j}
\quad\Longleftrightarrow\quad x\equiv y\pmod{2^j}.
$$

The generic algebraic identity behind this is

$$
(T_N(x)-T_N(y))xy=-N(x-y).
$$

All three factors `x`, `y`, and `N` are units, so divisibility is preserved in
both directions. For `h_N(x)=N+1-(x-1)^2`, vanishing modulo every lower power of
two is invariant along finite orbit prefixes. The fixed-point criterion is
exactly `T_N(x)=x ↔ h_N(x)=0` in `ZMod (2^k)`. `ofOdd` connects odd natural
inputs to the unit state space.

These statements have no width cap. The unit-valued map is `noncomputable`
because it extracts a unit from an invertibility proof. An executable
refinement and a charged bit-operation bound are still required for a
complexity claim.

## Actual iterates and the dyadic matrix formula

Use the centered coordinate `x-1` and matrix

$$
C=\begin{pmatrix}1&N+1\\1&1\end{pmatrix}.
$$

Let `(Uₙ,Dₙ)` be the result of applying `Cⁿ` to `(x-1,1)`. The proof establishes
simultaneously

$$
(T_N^n(x)-1)D_n=U_n,\qquad D_n\text{ is a unit}.
$$

The key recurrence is `Dₙ₊₁=T_Nⁿ(x)Dₙ`. Since actual states are units,
denominator invertibility follows by induction; it needs no extra denominator
hypothesis.

For an odd natural parameter `N`, embedded into the dyadic ring, let
`(aⱼ,bⱼ)` be the existing natural dyadic coefficients for `N+1`. The main bridge is

$$
\boxed{(T_N^{2^j}(x)-x)(a_j+b_j(x-1))=b_jh_N(x).}
$$

`dyadicDenominator_isUnit` proves that the displayed denominator is a unit.
`iterate_dyadic_divisibility_iff` therefore gives, for every modular element `d`,

$$
d\mid T_N^{2^j}(x)-x
\quad\Longleftrightarrow\quad d\mid b_jh_N(x).
$$

This closes the connection between actual iterates and the existing matrix
coefficient development.

## Exact returns at powers of two

The existing coefficient theorem gives `bⱼ=2^j wⱼ`, with `wⱼ` odd. Its cast
into the dyadic ring is therefore a unit. Cancelling this second unit in the
new displacement identity proves `iterate_dyadic_return_iff`:

$$
\boxed{T_N^{2^j}(x)=x
\quad\Longleftrightarrow\quad
2^j h_N(x)=0\text{ in }\mathbb Z/2^k\mathbb Z.}
$$

This is an exact return test for the actual iterate, for every `k`, odd natural
`N`, `j`, and unit state `x`. No period classification is assumed.

## Least period and all return times

Let `h=h_N(x)` in the dyadic ring. For a natural exponent `r`, assume exactly

$$
2^r h=0,\qquad r>0\Longrightarrow 2^{r-1}h\ne0.
$$

`minimalPeriod_eq_two_pow_of_signature` and
`iterate_return_iff_dvd_two_pow` prove

$$
\operatorname{minimalPeriod}(T_N,x)=2^r,\qquad
T_N^n(x)=x\quad\Longleftrightarrow\quad 2^r\mid n
\quad(n\in\mathbb N).
$$

These hypotheses concern scalar multiplication in the modular ring; they do
not assume a period. The proof converts them to a return at `2^r` and a
non-return at the preceding power, then applies the prime-power minimal-period
lemma. The `r=0` case is a fixed point and the return-time theorem includes
`n=0`. The [dyadic extension](DYADIC-PROGRESS.md) now supplies the explicit valuation
specialization in individually compiled modules and complete source for the
stronger orbit-index valuation law. Its combined verification remains pending;
the full orbit census is still open.

## Candidate-list size in the specified information model

Let `B` be a finite collection of ordered pairs `p<q` of distinct primes in the
upper half of `[0,M)`, with both endpoints invertible modulo `M` and a common
product residue. Any candidate set `S ⊆ [0,M)` supplying a proper nontrivial
gcd witness for every pair satisfies `|B|≤|S|`.

The proof first shows that a proper gcd witness in that interval must equal
one endpoint. Modular cancellation shows that pairs sharing an endpoint in
the residue bucket coincide. This supplies the injection needed for the
cardinality bound. A set of exactly `|B|` endpoints attains the bound, and the
list version counts repeated entries. Attainment is an existence theorem;
it does not provide an efficient constructor from the common signature.

The finite-summary theorem gives `|B|≤|C|K` when a finite summary set `C`
identifies the residue and each summary supplies at most `K` candidates.
With the explicit hypothesis `|C|≤M·2^a`, the conclusion is `|B|≤M·2^a·K`.
An asymptotic prime-pair census is not assumed. The information restriction
does not cover arbitrary algorithms using the full product.

## Algebraic replacement for the historical native check

The archive `prediction-checks/ExactCountBit.lean` keeps its original
`native_decide` proof. The new certificate proves its statement using ordinary
kernel checking and strengthens it to an entire residue class.

The discriminant and fifteen modular squarings establish

$$
49686^2-4(15849)\equiv53021\pmod{65537},\qquad
53021^{32768}\equiv-1\pmod{65537}.
$$

The prime modulus and the finite unit-group cardinality prove the needed
Fermat identity. Hence 53021 cannot be a square. For all natural pairs,
without primality assumptions,

$$
pq\equiv15849\pmod{65537}
\Longrightarrow
\left\lfloor\frac{((p+1)(q+1)\bmod65537)}{65536}\right\rfloor=0.
$$

`exactBitOfAnyFactorPair` recovers the exact historical numerical statement
as a corollary. The new result has no native-evaluator axiom.

## Reproduce and audit

Pinned environment: Lean 4.35.0, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
lake build
lake env lean Audit.lean
```

The preserved [ordinary Lake build](verification/lake-build.log) covers the
original eight-module bundle and passed, completing 1,327 jobs. It does not
serve as a build receipt for the pending extension. It reports five module-format advisories for the unchanged imported
`KnownNReversibility` source. The original isolated proof compilation reports zero warnings.

The current audit selects all sixteen mathematical modules, including private
and generated helpers, and follows their axiom dependencies. Any dependency
outside the three standard axioms fails the audit. The preserved 130-constant
receipt covers the original eight modules; the expanded audit is pending.

To run the isolated fresh-build procedure on the expanded source set:

```sh
python verify.py --lean /path/to/lean --mathlib /path/to/prepared/mathlib \
  --output-dir verification/2026-12-02-dyadic-extension
```

The verifier checks the compiler commit, actual Mathlib checkout revision,
aggregate/audit module agreement, every source compilation, warnings, and the
complete terminal axiom report. It creates a fresh output directory and only
writes a success receipt after all checks pass. The receipt records source
hashes, timings, and exact declaration names. Prepared dependency objects are
used; Mathlib itself is not independently rebuilt by this script.

## Obligations after the original bundle

The [extension report](DYADIC-PROGRESS.md) records the progress on the first two
items and the checks still required for its current proof drafts.

1. Identify the scalar annihilation exponent from the truncated two-adic
   valuation of the signature, then establish the full orbit census.
2. Prove the stronger relationship between orbit-index distance and state
   distance, with all congruence and nonzero hypotheses stated explicitly.
3. Refine the mathematical recurrences into executable implementations and
   connect their charged operations to bit-machine execution.
4. Supply a uniform factor-revealing selection rule from the full product,
   together with the desired cost bound. The present theorems leave that
   selection problem open.

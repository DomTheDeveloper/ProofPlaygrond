# Known-N reversibility: verified proof core

**By Dom the Developer.**

This project contains 26 general Lean theorems. It verifies substantive algebraic
and arithmetic parts of the accompanying paper. The entire orbit theorem and its
complexity conclusions are not yet formalized.

## What is checked

| Component | Formal result |
|---|---|
| Operand erasure | The quotient-controlled XOR map is an involution; on a product it takes `(p,q)` to `(0,q)` and back. |
| Partner inversion | `x ↦ N*x⁻¹` is an involution in every commutative group. |
| Translated inverse | Explicit inverse witnesses satisfy the required identities in every commutative ring. Unit witnesses are hypotheses. |
| Orbit polynomial | The denominator-cleared identity `h(T(x))*x² = -N*h(x)` and the matrix displacement numerator are checked algebraically. |
| Factor gap | The identities `h(pq,p)=p*(2-(p-q))`, `h(pq,q)=q*(2+(p-q))`, and `(p-q)²+4pq=(p+q)²` hold in every commutative ring. |
| Matrix construction | The explicitly defined 2-by-2 matrix powers match the recursive dyadic coefficient formulas. |
| Exact doubling valuation | For even `A`, the diagonal coefficient is odd and the other coefficient is `2^j*w` with `w` odd. Consequently `2^j` divides it and `2^(j+1)` does not. |
| Public seed | For all odd natural operands, at least one operand occupies the residue class selected by the public seed rule. This is residue coverage, not an independent formal proof of orbit reachability. |
| Narrow product window | Two natural numbers in the same interval of width strictly below a modulus cannot have equal residues unless they are equal. Product-interval bounds therefore certify an exact product from its low residue. |
| Reverse boundary list | If an explicitly supplied list contains the correct boundary state, reversing the list contains the original input. Filtering by a valid predicate preserves that input; the unfiltered candidate count equals the boundary-list length. |

The exact coefficient theorem uses the conjugate matrix
`C = [[1,A],[1,1]]`, with `A=N+1`. Its coefficients begin with `(1,1)`
and square by

```text
a_next = a*a + A*b*b
b_next = 2*a*b.
```

`dyadicCoefficients_matrix` identifies these coefficients with `C^(2^j)`.
`dyadicCoefficients_odd_part` and
`dyadicCoefficients_next_power_not_dvd` prove the precise power of two in `b`.
These are all-width induction proofs; they are not finite computation checks.

## Limits of the formal scope

No theorem in this project states that factors can be selected in polynomial
time. The full modular orbit classification, its finite-cardinality argument,
and the connections between modular domains, unit witnesses, residue classes,
and reachability still require formalization. The boundary-list result assumes
an actual list containing the correct state; it does not construct a short list.
The proof does not erase the remaining operand after quotient-controlled XOR.

## Reproduce locally

The exact pinned compiler is Lean 4.35.0, release commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; mathlib is release `v4.35.0`.
With a locally built mathlib checkout, run:

```sh
python3 verify.py --lean /path/to/lean-4.35.0/bin/lean --mathlib /path/to/mathlib4
```

The verifier performs only two targeted compilations, checks every theorem's
terminal axiom dependencies, rejects prohibited proof constructs, and writes
`verification.log` and `verification.json`. It never accesses the network or
dispatches GitHub Actions. No repository-wide build is required.

Alternatively, in a normal Lake installation with dependencies already
available, use the pinned `lean-toolchain` and `lakefile.lean` and run a targeted
`lake build KnownNReversibility`, followed by `lake env lean Audit.lean`.

`Audit.lean` contains an explicit `#print axioms` command for all 26 theorems.
The receipt states the formal scope and records the exact local source hashes.

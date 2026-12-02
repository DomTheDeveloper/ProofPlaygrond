# Reversible prime-multiplication contracts in Lean

By **Dom the Developer** · December 2, 2026

The source uses Lean 4.35.0 and mathlib v4.35.0. The compilation receipt records
the checked source hash and the printed axiom dependencies.

## Proved

- A NOT, CNOT or Toffoli gate is its own inverse on every bit-register state.
- Reversing a gate list is both a left and a right inverse for the whole circuit.
- Every such circuit is injective; reversal preserves the exact gate count.
- If a `2*k`-wire circuit maps the encoded pair `p || q` to its padded product
  for every ordered prime pair `2^k > p > q`, its reverse recovers that pair.
- A polynomial gate-count bound is preserved under reversal.
- A compact correct forward family, if supplied, gives a compact inverse family.
- The actual one-Toffoli circuit is correct for every ordered prime pair at
  factor width two; its inverse is correct and its gate count is one.
- The supplied eight-gate circuit is correct for all six ordered prime pairs at
  factor width three; its inverse is correct and its gate count is eight. This
  is a kernel-checked finite proof using `decide`, not `native_decide`.

The gate semantics are explicit. States are functions `Fin n → Bool`, and each
gate flips one target bit under zero, one or two controls. The control wires
are required to differ from the target. The two Toffoli controls are distinct.
No additional state wires are introduced in these definitions.

## Conjectures and scope

`CompactPrimeMultiplication` is a named proposition for a correct circuit family
with a polynomial gate bound. It is **not proved** and is only the nonuniform
part of the desired conjecture.

`UniformCompactPrimeMultiplication` has an explicit argument
`PolytimeSynthesis : CircuitFamily → Prop`. That argument must be supplied by a
separate formal model of deterministic polynomial-time circuit synthesis.
This file does not construct that model or prove that any family satisfies it.
In particular, writing a function from `k` to a circuit is not treated as
evidence that the circuit can be synthesized efficiently.

The finite permutation-extension theorem, its cycle-length bound, and the
external NCT synthesis theorem remain written proofs in the accompanying
paper. They are not claimed to be formalized by this file.

## Reproduce

With the specified Lean and mathlib versions installed:

```sh
cd problems/rsa/lean/reversible-prime-multiplication
lake update
lake exe cache get
lake env lean ReversiblePrimeMultiplication.lean
```

The generic and two-bit proofs use the standard logical axioms `propext` and
`Quot.sound`. The three-bit finite decidability proof additionally uses the
standard `Classical.choice` axiom. No checked proof depends on `sorryAx` or any
asserted compactness/factoring conjecture.

[Paper](../../papers/reversible-prime-multiplication/)

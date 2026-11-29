# Binary Multiplication with Missing Digits Is NP-Complete

Can the erased digits of a binary long multiplication be filled consistently? The paper proves NP-completeness even when every digit of the multiplier is printed. Each exact cover of a Boolean incidence matrix corresponds to exactly one completed multiplication.

[Paper (PDF)](../paper.pdf) · [LaTeX source](../paper.tex) · [Main Lean theorems](binary-multiplication/BinaryMultiplication/Results.lean) · [Matsui's conjecture in Lean](matsui-statement/MatsuiBinaryRestoration.lean)

The [Lean proof project](binary-multiplication) verifies the reduction in both directions, equality of solution counts, a polynomial work bound for the printer, and a quadratic work bound for a witness verifier. The [formal conjecture](matsui-statement) specifies both decision languages in a Turing-machine model. Its two `NPComplete` propositions are formal statements. The paper supplies the source NP-hardness and the Turing-machine running-time argument needed for the full conclusion.

Matsui identified the binary case in 2013, on page 403 of [*NP-completeness of Arithmetical Restorations*](https://doi.org/10.2197/ipsjjip.21.402).

## Reproduce the Lean checks

With [elan](https://github.com/leanprover/elan) installed, run these commands from this directory. Each project pins its Lean toolchain and dependency revisions.

```sh
(cd binary-multiplication && lake exe cache get && lake build && lake env lean Audit.lean && lake env lean Examples.lean)
(cd matsui-statement && lake exe cache get && lake build)
```

The theorem `another_witness_iff` also shows that designating one cover preserves the existence of a different restoration. The examples compare all 16 two-by-two incidence matrices and all four assignments. The axiom audit reports the standard Lean foundations used by the main theorems.

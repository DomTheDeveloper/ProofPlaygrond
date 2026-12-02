# Universal Lean proof

By Dom the Developer.

`PrimePermutation.lean` is a standalone **Lean 4.35.0, Std-only** development.
It proves Euclid's lemma from the ordinary divisor definition of primality,
uniqueness for distinct descending prime pairs, and a general finite-labeling
permutation-extension theorem using reversible swaps. Applying the extension
to packing and multiplication proves one permutation on `Fin ((2^n)^2)` at
every width, with correct inverse recovery and extraction of both factors.

Key declarations:

- `PrimePermutation.descending_prime_pair_unique`
- `PrimePermutation.extend_finite_labelings`
- `PrimePermutation.exists_prime_permutation`
- `PrimePermutation.all_width_reversible_prime_multiplication`
- `PrimePermutation.inverse_recovers_both_fields`
- `PrimePermutation.recovery_for_every_promised_input`

The initial `BitRouteCore` arithmetic includes ascending pairs and squares as
general background. The `PrimePermutation.PrimePair` promise used in the main
theorem is **strict descending `p > q`**.

## Verify

```sh
python3 verify.py --lean /path/to/lean-4.35.0
```

The script compiles the source, generates the theorem axiom audit, rejects
unexpected compiler versions, admitted proofs, and unexpected axioms, and
writes `verification.json` and `verification.log`. The recorded run audits
24 theorem declarations. Its only axiom dependencies are the standard Lean
principles `propext`, `Classical.choice`, and `Quot.sound`.

The enumeration uses classical decidability and is marked **noncomputable**.
This is a proof of mathematical existence, not executable fast-factorization
code. It does not establish polynomial build time, gate count, inverse cost, or
storage. The paper's chain algorithm, controlled-bit-flip bound, two-leaf graph
path count, and NCT synthesis citation are not formalized here. The independently
checked C++ chain implementation is in `../verification/`.

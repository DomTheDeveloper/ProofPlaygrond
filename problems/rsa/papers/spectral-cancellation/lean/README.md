# Lean kernel audit

**Passed** on December 1, 2026. Lean 4.35.0, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Exact audited commit: `53567e07abe46c24b6c889437696ff0ee51b76c3` on a dedicated audit branch.

[GitHub Actions run 46762567285](https://github.com/DomTheDeveloper/math/actions/runs/46762567285), job 143054706394: success.

```
'SpectralCancellation.shifted_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCancellation.semiprime_decoder' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCancellation.mixed_conic_decoder' depends on axioms: [propext, Quot.sound]
'SpectralCancellation.collision_decoder' depends on axioms: [propext, Quot.sound]
'SpectralCancellation.dedekind_decoder' depends on axioms: [propext, Classical.choice, Quot.sound]
'SpectralCancellation.norm_mul' depends on axioms: [propext, Quot.sound]
'SpectralCancellation.carry_remainder' depends on axioms: [propext, Quot.sound]
'SpectralCancellation.discriminant_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No sorry/admit/native_decide/unsafe shortcuts or sorryAx/trustCompiler/ofReduce/ofReduceBool axioms. Two deprecated lemma-name warnings (if_pos, if_neg) did not prevent success.

Reproduce from this directory: `lake update`, `lake exe cache get`, `lake env lean SpectralCancellation.lean`. The verified file proves the finite-ring shifted count and algebraic decoders, carry remainder, reflection algebra and norm multiplication. It does not formalize the full analytic Dedekind/Gauss identities, conic point count, prime-power survivor formula, full reflected bands or C implementation correctness. Those have written proofs and independent tests.

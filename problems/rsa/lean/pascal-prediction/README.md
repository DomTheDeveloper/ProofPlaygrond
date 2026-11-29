# Pascal prediction and RSA-280

This standalone Lean 4.35.0 project uses mathlib v4.35.0. Its [subject catalogue](../../artifacts/pascal-prediction/claims.md) identifies manuscript-only proofs, historical kernel-checked results, empirical measurements and open propositions.

| Module | Content |
| --- | --- |
| [Challenge](PascalPrediction/Challenge.lean) | RSA-280, square-root bounds, 97 indivisibility certificates, query budgets and the finite 51% threshold |
| [Arithmetic](PascalPrediction/Arithmetic.lean) | Half-word equation, root difference, residue classes and midpoint identities |
| [Coding](PascalPrediction/Coding.lean) | Exact cancellation of distinct binary characters, polynomial collision counts, row selection from a finite menu, list-bound algebra and the two-word identity |
| [Interpolation](PascalPrediction/Interpolation.lean) | Vanishing with multiplicity, many-row specialization and the finite-field seed root count |
| [Midpoints](PascalPrediction/Midpoints.lean) | Periodic bit-mask doubling, necessity of each modular test, the empty intersection and the million-midpoint exclusion |
| [Finite](PascalPrediction/Finite.lean) | Degree-nine binary field modulus certificate and minimum menu size at the 51% threshold |
| [Words](PascalPrediction/Words.lean) | Constructs the 97 full words from the public integer and rejects each as the true arithmetic word of any odd factorization |
| [Connections](PascalPrediction/Connections.lean) | Relates the polynomial root and degree theorems to their statements from the paper |
| [Threshold](PascalPrediction/Threshold.lean) | General finite-menu obstruction and the 18-bit field parameters that exclude the entire guaranteed list-decoding regime |
| [Wide](PascalPrediction/Wide.lean) | Exact trillion-midpoint cover predicate, numerical gap certificate, and the implication from modular coverage to the factor-gap bound |
| [Paper](PascalPrediction/Paper.lean) | Precise predictor, model of deterministic bit computation, analytic limit, entropy parameters, finite query and census statements |

To compile this project and print its terminal axiom dependencies, run the following from this directory.

~~~sh
lake build PascalPrediction
lake env lean Audit.lean
~~~

The exact results of individual submissions are recorded in the [verification notes](../../artifacts/pascal-prediction/verification.md). The [original one-bit Lean files](../projects/pascal-one-bit/) and [earlier count decoder](../projects/pascal-bounds/CountDecoder.lean) remain the canonical versions of those proofs.

The optional [HTTP audit](../../code/pascal-prediction/lean_audit.py) checks immutable Git blobs, groups their files in dependency order, and requires named axiom output plus a source-specific sentinel from the verifier. An empty success response fails this audit.

The [immutable compiler receipts](../../artifacts/pascal-prediction/lean-audit.json) cover all 11 modules and 71 theorem or lemma declarations. Three dependency-ordered source groups passed with zero errors or failed declarations.

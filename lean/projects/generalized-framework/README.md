# Generalized finite sieve framework

By Dom the Developer.

This preserved package contributes 20 source modules under the master `RSA/` directory. Its historical inventory contains 337 public theorems and 437 public named declarations, with nine private supporting lemmas covered transitively. Fresh replay status is governed by the master checker’s source-matched verification receipt; historical records are explicitly kept under `provenance/`. The source-family counts and evidence distinctions are recorded in `../../SOURCE-CROSSWALK.md`.

From the master Lean directory, compile the targeted `RSA.GeneralizedFramework` module, then run this project's `Audit.lean`. It imports only the standard library and the 20 listed local RSA modules. No Mathlib dependency is needed. The supported version is Lean 4.35.0.

The framework proves exact preservation and composition of finite filters, finite coverage, shared signatures, observation-fibre limitations, representative reconstruction, periodic aggregation, exact predicate-call counters, declared work charges, and preparation/reuse accounting. Source definitions distinguish completeness, separation and existence, including the premises required for singleton correctness.

The complexity guarantees refer to explicit predicate calls or supplied arithmetic charges. They do not certify bit complexity of an arbitrary implementation, candidate generation, or a fast general factorization method. The original explanatory document is preserved as `provenance/README-original.md`; its experimental links and reproduction script refer to the original project, not newly executed experiments.

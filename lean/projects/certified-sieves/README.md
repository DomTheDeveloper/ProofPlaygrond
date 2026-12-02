# Certified arithmetic sieves

By Dom the Developer.

The 25-module release and its standalone concatenation `CertifiedSieves.lean` contain 445 public theorems. A separately discovered 26th module, `Sieve/AggregatePeriod.lean`, contributes 17 additional theorems and is preserved as an extension. `ExtendedSieves.lean` imports the standalone release and includes those same extension proofs with only their imports adapted. Do not count the concatenation a second time. The source project is pinned to Lean 4.19.0; this pin remains unchanged. The active master port, `../../Research/CertifiedSieves.lean`, combines all 462 theorems and has completed fresh Lean 4.35.0 compilation and exact axiom-name coverage. Every original theorem statement and assumption is preserved; see `../../audit/certified-sieves/verification.json` and `statement-preservation.json` in that audit directory.

To check the complete standalone source and all 445 axiom reports using the pinned compiler, run:

```sh
lean -j 1 -DwarningAsError=true -o CertifiedSieves.olean CertifiedSieves.lean
LEAN_PATH=. lean -j 1 -DwarningAsError=true ExtendedSieves.lean
```

To use the individual modules, build the `Sieve` Lake target. `Sieve.lean` imports the original 25 release modules. The 26th extension is reached through `ExtendedSieves.lean` in the standalone route. Import either that modular library or the standalone concatenation in one environment: both declare the same names. The standalone source contains the complete axiom audit.

Theorems cover finite sieve semantics, expression compilation, information fibres, exact coefficient normalization, floor-difference identities, all-degree weighted cancellation, interval atlas composition, checked polynomial periods, cached aggregate evaluation, cache-magnitude bounds, and genuine full-period obstructions. Full-period telescoping examples explicitly prevent promoting a period lower bound into a universal summation lower bound.

Historical empirical tests and timings have not been rerun in this consolidation. Their original narrative and records are preserved under `provenance/` and the explanatory source documents. Only proof sources, documentation, theorem inventory and verification records are included here. Python implementation and experiment scripts remain in the original package, so their commands in the historical documents are not reproduction instructions for this proof copy.

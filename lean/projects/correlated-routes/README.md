# Correlated bit-route proofs

By Dom the Developer.

Lean 4.35.0, standard library only. The standalone `CorrelatedBitRoutes.lean` bundle contains the same declarations as the preserved component modules; count its 84 audited theorems only once. `Audit.lean` imports that standalone bundle.

```sh
lean -j 1 -DwarningAsError=true -o CorrelatedBitRoutes.olean CorrelatedBitRoutes.lean
LEAN_PATH=. lean -j 1 -DwarningAsError=true Audit.lean
```

The proofs construct an assignment graph for supplied distinct bit words, prove exactly two satisfying assignments, recover the numerical factor sum from retained common/differing labels, and decode the pair from that sum and the product. They also prove the equal-factor boundary and necessary cross-cut correlations. These are assignment-graph results; they do not assert exactly two ordinary topological paths. Efficient construction of the correct labels from the product alone remains an open obligation.

The project is isolated because its standalone bundle redeclares names also present in the component sources and in related graph projects. Import the standalone bundle or its component modules, never both. Historical explanatory text is in `README.txt`; fresh audits and historical records have distinct filenames.

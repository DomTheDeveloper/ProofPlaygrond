# Signed midpoint proofs

Run **lake build** with the pinned Lean 4.35.0 toolchain and Mathlib release. To reuse the upstream binary cache run **lake exe cache get** first. The package is separate from the repository's standard-library-only RSA build.

| Module | Scope |
| --- | --- |
| [Geometry](SignedMidpoints/Geometry.lean) | Integer cut comparisons, empty half-sum branch, modular veto, local interval margin, product of signs, polynomial divisibility, quadratic exclusion and the Pollard inference. |
| [Analytic](SignedMidpoints/Analytic.lean) | Real coefficient and sign identities, derivatives in the larger-factor parameter, signed Euler-factor algebra, Mathlib's imprimitive L-function identity, derivative of the marked real Euler expression, noise scaling, power sums and doubling. |
| [Measurements](SignedMidpoints/Measurements.lean) | Harmonic coordinates, decoding and radius formulas, odd and dyadic candidate densities, numerical budgets, finite character sums and evaluator requirement. |
| [Instances](SignedMidpoints/Instances.lean) | Exact product witnesses, bit flips, public integer coordinates, first logarithmic cuts and two verified polynomial exclusions. |
| [RecordedClaims](SignedMidpoints/RecordedClaims.lean) | Precise propositions or expressions for large external searches, the local-count bound, spectral smoothing and interval estimates. These declarations do not assert their propositions as theorems. |

The proof of each arithmetic exclusion checks integer constants and invokes quadratic_exclusion. It requires neither a primality test nor a trusted lattice reducer. The eight product theorems establish multiplication. Their primality evidence comes from FLINT. The coarser scan bounds, full-cohort results, Hensel counting and density limits, Gaussian tail analysis, analytic identifications and the externally cited small-root and zero-location theorems have source proofs or computational records in the evidence bundles. Their complete derivations have not all been reconstructed in Lean. The runtime-bounded direction predicate is an open specification. No efficient evaluator is assumed.

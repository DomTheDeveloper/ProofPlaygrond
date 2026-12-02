# Factoring and restoration statements

| Statement | Scope and proof location |
| --- | --- |
| Decode the upper word with one square root | [UpperWord.decode_family](projects/upper-words/UpperWord.lean) proves functional correctness. The paper gives the polynomial bit-cost argument. |
| Two concrete 2,048-bit decodings | [UpperWordExamples](projects/upper-words/UpperWordExamples.lean) checks both output pairs. Primality uses the separately verified order certificates. |
| Direct decoder on inputs congruent to one modulo four | [UpperWord.diagonal_mod_four](projects/upper-words/UpperWord.lean) proves its two candidate factors coincide. |
| Advice lower bounds for forecasting carries | [CarryInformation](projects/upper-words/CarryInformation.lean) proves the weighted counts and the exclusion of 598 advice bits for exact coverage of the 1,024-bit low-product window. |
| Useful multiplier below 16N | [SmallMultiplierExists](projects/upper-words/MultiplierQuestions.lean) states the existence theorem. Its [CRT proof](projects/upper-words/MultiplierProof.md) is also in [section 7](../artifacts/upper-words/paper.pdf). The special case for 77 is checked in Lean. |
| Efficient discovery of a useful multiplier or a suitable gap list | [MultiplierSearch and GapSearch](projects/upper-words/MultiplierQuestions.lean) are open specifications parameterized by a binary polynomial-time machine model. The caller must supply that model. |
| Restoration, bounded carry errors and interval search | [Restoration](projects/nested-restoration/) · [carry recurrence](projects/carry-recurrence/) · [interval bounds and witnesses](projects/interval-residues/). |
| Sharp shared-coordinate collision threshold | [SharedCoordinateInjectivity](RSA/SharedCoordinateInjectivity.lean) proves that distinct rows of positive common product `M` and equal coordinate `aq+bp` require `M ≥ 2pq` when natural `p,q` are positive and coprime. The threshold is attained; the separate two-row fibre bound does not bound total rows or scan overlap. |
| Complete raw discriminant-residue periods | [QuadraticPeriods.discriminant_least_period](RSA/QuadraticPeriods.lean) proves least positive period `m/2` if `4 ∣ m`, and `m` otherwise, for every positive modulus. This classifies raw residue values, not Boolean square-residue acceptance. |
| Sharp support of exact discriminant squareness | [DiscriminantSupport.accepted_bounded](RSA/DiscriminantSupport.lean) proves `−(K+1) ≤ s ≤ K+1` when `K > 0` and `s²-4K` is an integer square; `accepted_endpoint` attains the upper bound. No positive global period preserves this exact predicate on all nonnegative coordinates. |
| Applicability of cached periodic aggregation | [GeneralizedFramework.exact_discriminant_not_periodic](RSA/GeneralizedFramework.lean) rules out the required positive global period for any Boolean test exactly representing discriminant squareness when `0 < multiplier*N`. Periodic modular necessary conditions, finite-window coincidences, and other evaluators are not excluded. |

Run `lake build` and `lake env lean Audit.lean` in the upper-words project. The project pins Lean 4.35.0. The other formal projects retain their own pinned environments. [Original declaration index](declarations.tsv).

The four arithmetic entries above use the shared Lean 4.35.0 standard-library project and its [targeted generalized-sieve replay](projects/generalized-sieve/README.md#reproduce-this-result). Their completed proofs establish no factoring runtime bound or speedup.

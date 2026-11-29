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

Run `lake build` and `lake env lean Audit.lean` in the upper-words project. The project pins Lean 4.35.0. The other formal projects retain their own pinned environments. [Original declaration index](declarations.tsv).

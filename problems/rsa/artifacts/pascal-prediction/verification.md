# Verification notes

- The standard-library RSA-280 Python replay was executed from public commit bc7e78122b870a4d13b4ca6054a38ad5403dd425. The returned object matched every field of the JSON witness. The numerical checks included rank 155, a 159,908-hit shortfall and 48 exact square tests.
- The literal RSA-280 size, root, residue, gcd and grid checks in Challenge.lean were accepted in Lean 4.35.0 with mathlib. The product certificate used no axioms. The final indivisibility and 97-word threshold checks reported propext and Quot.sound.
- The Arithmetic.lean check reported acceptance and no errors. The audited word and midpoint algebra used propext and Quot.sound. The coprime root-difference proof also used Classical.choice.
- The independent bit-mask calculation returned zero for the intersection of all 19 wheels, covering every offset. Exhaustive enumeration of the four-by-four binary grids reproduced all 16 offset histograms recorded in the separate witness.
- Propositions named in the [claim register](claims.md) are mathematical statements. A declaration of type Prop neither supplies its proof nor certifies an implementation or its running time.

Two independently implemented enumerations excluded the first 2^40 consecutive Fermat midpoints on RSA-280. Both exhausted all candidates using moduli at most 163, and both gave the same 254-bit lower bound for the factor gap. The numerical coverage of the larger interval is an independent computational result. Wide.ResidueCover names the finite Lean proposition; gap_of_cover takes that proposition as an explicit hypothesis.

The per-file Lean check on Coding.lean verified half_of_different, menu_collision_card, stitched_budget and list_cap. Their audit lists contain only standard Lean axioms. A separate two-root lemma in the same file needed a proof repair after the first check.

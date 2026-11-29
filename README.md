# Math

Finished Lean formalizations and their accompanying papers, organized by subject.

## Computational complexity

### [Binary Multiplication with Missing Digits Is NP-Complete](problems/missing-digits/)

Can the erased digits of a binary long multiplication be filled consistently? Even with a fully printed odd multiplier, deciding existence is NP-complete, counting completions is #P-complete, and deciding whether a supplied solution has a second completion is NP-complete. The paper proves these consequences of a solution-preserving reduction from Exact Cover. Lean verifies the original reduction, witness correspondence, and printer and verifier work bounds.

[Paper (PDF)](problems/missing-digits/paper.pdf) · [LaTeX source](problems/missing-digits/paper.tex) · [Lean](problems/missing-digits/lean/)

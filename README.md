# Math

Finished Lean formalizations and their accompanying papers, organized by subject.

## Computational complexity

### [Binary Multiplication with Missing Digits Is NP-Complete](problems/missing-digits/)

Can the erased digits of a binary long multiplication be filled consistently? The paper proves NP-completeness even when the multiplier is fully visible. A solution-preserving reduction sends each exact cover to one completed multiplication. Lean verifies this correspondence and bounds the work of the puzzle printer and witness verifier.

[Paper (PDF)](problems/missing-digits/paper.pdf) · [LaTeX source](problems/missing-digits/paper.tex) · [Lean](problems/missing-digits/lean/)

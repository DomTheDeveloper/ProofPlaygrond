# Binary Multiplication with Missing Digits Is NP-Complete

Can the erased digits of a binary long multiplication be filled consistently? Even with a fully printed odd multiplier, deciding existence is NP-complete, counting completions is #P-complete, and deciding whether a supplied solution has a second completion is NP-complete. The paper proves these consequences of a solution-preserving reduction from Exact Cover. Lean verifies the original reduction, witness correspondence, and printer and verifier work bounds.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean](lean/)

[Original manuscript, November 28, 2026](https://github.com/DomTheDeveloper/math-playground/commit/0f837dfe2b8f7213b33a631777eeee34b9827760).

Lean proves the reduction, its bijection and work bounds. The paper supplies the Turing-machine complexity argument and the counting and uniqueness consequences.

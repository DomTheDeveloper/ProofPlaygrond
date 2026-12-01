# The Constant-Floor Spectrum, Machine-Checked

A kernel-checked Lean 4 proof of the Spectrum theorem of *The Missing Two and the Last Constant Floor*.

- [paper.md](paper.md) — readable rendering
- [paper.tex](paper.tex) — LaTeX source (build the PDF with `pdflatex paper.tex`, run twice; or via `../../build_papers.py`)
- [Lean development](../../lean/projects/constant-floor-spectrum/) — `RSA.Spectrum`, builds with `lake build`; `Audit.lean` prints the per-theorem axiom lists
- Companion: [The Missing Two and the Last Constant Floor](../constant-floors/) · [Atlas explorer](../../artifacts/constant-floors/)

The six theorems (`spectrum_upper`, `spectrum_realize`, `K_two`, `K_two_mem`, `integer_floor_le_32`, `floor_32_realized`) are proved against Lean 4.35.0 + mathlib `56a0058`, depending only on `propext`, `Classical.choice`, `Quot.sound`. The paper is about which constants the sum-of-squares family can output; it makes no claim about factoring any `N` (every form is a function of the secret ratio `p/q`).

# Binary Multiplication with Missing Digits Is NP-Complete

**Dom the Developer** · Original manuscript: **November 28, 2026**

Can the erased digits of a binary long multiplication be filled consistently? Even with a fully printed odd multiplier, deciding existence is NP-complete, counting completions is #P-complete, and deciding whether a supplied solution has a second completion is NP-complete. The paper proves these consequences of a parsimonious reduction from Exact Cover: every exact cover gives exactly one completed multiplication tableau, and every completion gives an exact cover.

[Illustrated paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean](lean/) · [Worked examples (Python)](examples.py)

[Original manuscript, November 28, 2026](https://github.com/DomTheDeveloper/math/commit/0f837dfe2b8f7213b33a631777eeee34b9827760).

## Result and prior work

The input is an ordinary, fully expanded binary long multiplication with independent erased digits, canonical numeral widths, and every partial product present. One operand is printed completely, including in the odd-multiplier restriction. Other product digits remain blank. This is a restoration problem; its theorem does not classify the complexity of factoring a fully specified integer.

[Matsui (2013)](https://doi.org/10.2197/ipsjjip.21.402) proved hardness for every fixed base at least three and explicitly raised the binary case on page 403. [Knuth's Pre-Fascicle 9B](https://www-cs-faculty.stanford.edu/~knuth/taocp.html), exercise 68 and its answer, also gives a count-preserving Exact Cover construction for decimal skeleton multiplication. The present paper addresses base two using binary selector bits, a printed multiplier, separated coefficient blocks, and leading-bit guards. It does not claim that the general connection between Exact Cover and multiplication restoration is new.

## Formal scope

The Lean development proves the original reduction's coefficient readout, canonical witness bijection, equality of solution counts, preservation of a designated alternative witness, and explicit printer and verifier work bounds. The paper supplies the encoded-language and Turing-machine complexity argument, the circuit-to-cover counting reduction, and the odd-multiplier and uniqueness consequences.

The two NP-completeness propositions in `lean/matsui-statement/` are stated proof targets. The bridge from the typed printer/verifier and their charged work model to that library's serialized language and `IsPolyTime` predicate remains unformalized. Accordingly, the package does **not** describe its entire NP-completeness theorem as already kernel-checked. The existing Lean source, examples, and axiom claims are unchanged in this publication edition.

## Inside the paper

- Exact puzzle syntax, bit-string serialization, and NP membership.
- Carry-free coefficient packing, canonical widths, and a two-way witness correspondence.
- Polynomial size and a uniform reduction algorithm.
- Counting, parity, a supplied second solution, and tractable restrictions.
- Four illustrated examples and an explicit map to the checked Lean statements.

Run `python3 examples.py` from this directory to reproduce the finite examples.

## Build the PDF

The LaTeX source is self-contained: all figures are native TikZ, and the bibliography is embedded. No external images, `.bib` files, or project macros are required. Use pdfLaTeX with the standard TeX Live packages `geometry`, `fontenc`, `lmodern`, `microtype`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `xcolor`, `fancyhdr`, `hyperref`, and `tikz` (including `arrows.meta`).

```bash
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

The second pass resolves internal references and citations. The paper retains its original manuscript date. [Document checks](document-checks.json) record the current PDF build and page inspection; they do not replace the mathematical or Lean verification records.

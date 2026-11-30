# One Product, Many Characters

## Index maps, residue information, and the factoring boundary

By **@DomTheDeveloper** · November 30, 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Markdown](paper.md) · [Web page](https://domthedeveloper.com/math/problems/rsa/papers/index-map/) · [Exact verifier](../../code/index-map/) · [Evidence](../../artifacts/index-map/)

For a prime modulus and a chosen primitive root, discrete-log indices turn multiplication into addition. Every multiplicative character of that cyclic group is a projection of the index; arbitrary finite unit groups use vectors of cyclic coordinates. The paper proves these statements, the exact count of residue-pair decompositions, and the relevant CRT identities. It also explains the profinite ring formulation, separates character theory from computation costs, and supplies an explicit elliptic-curve factorization witness.

This is an exposition and synthesis of classical results with fresh reproducible checks. The scope does not include a classification of all efficient public functions, a factoring lower bound, or a new general RSA factoring algorithm. The finite runs support the implementation; the universal assertions have written proofs.

## Reproduce

From the repository root, run the finite checks with Python 3.10 or newer on Linux:

```sh
python3 problems/rsa/code/index-map/verify.py --output /tmp/index-map-replay
```

To build the PDF with TeX Live, enter this directory and run:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The standalone LaTeX can also be regenerated from the Markdown and style source with Pandoc:

```sh
pandoc paper.md --standalone --toc --number-sections \
  --include-in-header=header.tex -V geometry:margin=0.88in \
  -V fontsize=11pt -V colorlinks:true -V linkcolor:teal \
  -V urlcolor:teal -V toc-depth:2 -o paper.tex
```

The recorded run covers 11,180 ordered unit pairs, 98,608 character cases, 3,000 distinct semiprimes of at most 19 bits, and 1,160,877 unit-fiber pairs across moduli 2 through 200. The receipt distinguishes build, setup, lookup, verification, index storage, and peak memory. The original draft's unprovided run is not presented as reproduced evidence.

The curve example uses `N=91`, `y^2=x^3+2x+1`, and `P=(0,1)`. The attempted third doubling encounters a denominator with gcd 13. Local orders, affine counts, and the full projective CRT count are independently checked.

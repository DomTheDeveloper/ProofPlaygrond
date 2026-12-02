# Correlation Faces in Prime Multiplication Polytopes

**Dom the Developer**

Original research: November 28, 2026 · Publication edition: December 2, 2026

*Superpolynomial lower bounds for exact real linear descriptions*

[PDF · 8 pages](paper.pdf) · [Self-contained LaTeX](paper.tex) · [Reading page](https://domthedeveloper.com/math/problems/rsa/main/product-hulls/) · [Main RSA papers](../)

## Results and scope

The article gives two complete written constructions of correlation polytopes as projections of faces of prime-product hulls:

- For every sufficiently large factor width $w$, the hull of ordered $w$-bit primes together with their binary product has extension complexity $2^{\Omega(\sqrt w)}$. The same bound holds when the product must have full natural width $2w$.
- An infinite family of output-only hulls of prime multiples has extension complexity $2^{\Omega(\sqrt W)}$ in its padded width $W$. The public prime is fixed within each hull and may vary across the family; the cofactor bound and padding are part of the theorem.

The resource is the number of inequalities in an exact real linear extended formulation. The proofs use published results of Bourgain, Kaibel–Weltge, and Linnik, with attribution and references in the article. They establish no factoring-time lower bound or numerical guarantee at width 1024.

The existing [ProductHulls.lean](https://github.com/DomTheDeveloper/math/blob/main/problems/rsa/lean/RSA/ProductHulls.lean) checks finite rectangle and agreement identities and general address injectivity. [FiniteEvidence.lean](https://github.com/DomTheDeveloper/math/blob/main/problems/rsa/lean/RSA/FiniteEvidence.lean) checks four concrete output-bit values, without certifying primality. The full asymptotic theorems remain written proofs with cited external dependencies.

## Build

With a standard TeX Live installation, run twice:

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

No external figures, styles, code listings, or historical PDFs are required. The article includes the finite verifier inline.

## Supporting material

- [Sixteen finite witnesses](data/finite-face.csv) and [arithmetic verifier](data/finite_face.py).
- Figures: [address grid](figures/address-grid.png), [agreement face](figures/agreement-face.png), and [correlation tetrahedron](figures/correlation-tetrahedron.png); [figure source](../../figures.py).
- Earlier construction notes: [two prime factors](sources/two-primes.pdf) and [a public prime](sources/public-prime.pdf).
- [Sources and prior work](../../SOURCES.md) and [proof catalogue](https://github.com/DomTheDeveloper/math/tree/main/problems/rsa/lean).

# Equal GCDs among Seven Semiprimes

Seven distinct semiprimes force three equal pairwise gcds. Every six-element counterexample consists of two disjoint triangles of prime products, so each member is squarefree.

[Illustrated paper (PDF, 19 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Lean project](lean/)

[Original Lean proof, November 28, 2026](https://github.com/DomTheDeveloper/math/commit/c5fb9d3fba13134a5bd805fd3d92ec519e225659).

Lean proves the sharp threshold and classifies every six-element obstruction. Each consists of the three pairwise products from one triple of primes and the three pairwise products from a disjoint triple.

The threshold is an arithmetic instance of the two-element-set intersection theorem of Abbott, Hanson and Sauer (1972). [Original paper](https://doi.org/10.1016/0097-3165(72)90103-3)

## Inside the paper

- [Prime squares and private endpoints](https://domthedeveloper.com/math/problems/seven-semiprimes/paper.pdf#page=5) (p. 5)
- [Extracting a witness from seven inputs](https://domthedeveloper.com/math/problems/seven-semiprimes/paper.pdf#page=6) (p. 6)
- [The extremal pair of triangles](https://domthedeveloper.com/math/problems/seven-semiprimes/paper.pdf#page=15) (p. 15)

Run `python3 examples.py` from this directory to reproduce the finite examples.

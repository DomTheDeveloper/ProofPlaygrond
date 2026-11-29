# A Coloring for the Bound W(3,20) ≥ 389

A red-blue coloring of the integers from 1 to 388 avoids a red three-term arithmetic progression and a blue twenty-term progression. The explicit coloring gives the lower bound $W(3,20)\ge389$. The certificate can be checked by scanning each possible starting point and common difference.

[Illustrated paper (PDF, 18 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Lean](lean/) · [Worked examples (Python)](examples.py)

[Original Lean certificate, July 23, 2026](https://github.com/DomTheDeveloper/formal-conjectures/commit/42a4f6b4519ee9558728dab397785acf907f998f).

Ahmed, Kullmann and Snevily supplied the coloring bound. Kouril established the matching upper bound. The local certificate verifies the lower bound.

## Inside the paper

- [From existence to a lower bound](https://domthedeveloper.com/math/problems/w3-20/paper.pdf#page=3) (p. 3)
- [The geometry of the midpoint test](https://domthedeveloper.com/math/problems/w3-20/paper.pdf#page=5) (p. 5)
- [Trying to extend the coloring by one site](https://domthedeveloper.com/math/problems/w3-20/paper.pdf#page=17) (p. 17)

Run `python3 examples.py` from this directory to reproduce the finite examples.

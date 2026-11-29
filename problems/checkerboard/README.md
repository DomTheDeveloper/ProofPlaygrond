# No Three in Line on a Checkerboard

How many squares of one color can be selected on an $n$ by $n$ board if no three selected centers are collinear? For either color and every $n \ge 6$, the Lean development proves an upper bound of $2n-4$. Weighted counts along rows, columns, and diagonals give the bound for larger boards, with a separate argument at $n=6$.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean](lean/)

[Original proof, July 19, 2026](https://github.com/DomTheDeveloper/crl/commit/961e2faaf8747b4feda4b12742d6cfc8284291ba).

The July 19 source contains the all-size theorem. The July 23 audit checks the later packaged proof. Aujla, Prellberg and Sandhu report a July 21 communication of a moment proof and prove a stronger four-direction bound.

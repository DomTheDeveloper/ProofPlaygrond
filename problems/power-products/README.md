# The Eventual Minimum for Perfect-Power Products

For each fixed k > 1, a Lean proof gives the eventual minimum in OEIS A343881. For k = 12 it is 144 at every prime from 7 onward.

[Illustrated paper (PDF, 20 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Lean project](lean/)

[Original counterexample, July 23, 2026](https://github.com/DomTheDeveloper/formal-conjectures/commit/7db1d1a3347619a7c3f5d0662c43d77ed47e130e). General theorem added November 28, 2026.

If the gcd of the prime exponents of k is d and k = gᵈ, the eventual minimum is gᵈ⁺¹. The proof also characterizes exactly when Kagey’s original prediction is correct.

Peter Kagey proposed the radical formula in OEIS A343881. The trureturing project also gave the counterexample at 12 and proposed the corrected formula from numerical data. [OEIS](https://oeis.org/A343881) · [Earlier computation and conjecture](https://www.trureturing.org/research/kagey343881-powerproducts/)

## Inside the paper

- [The primitive integer on a ray](https://domthedeveloper.com/math/problems/power-products/paper.pdf#page=7) (p. 7)
- [Valuation rays in three dimensions](https://domthedeveloper.com/math/problems/power-products/paper.pdf#page=8) (p. 8)
- [The counterexample row](https://domthedeveloper.com/math/problems/power-products/paper.pdf#page=13) (p. 13)

Run `python3 examples.py` from this directory to reproduce the finite examples.

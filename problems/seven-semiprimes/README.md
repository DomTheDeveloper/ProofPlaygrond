# Equal GCDs among Seven Semiprimes

Seven is the least integer such that every set of that many distinct semiprimes contains three with equal pairwise gcds. A semiprime is a product of two primes, which may be equal. The set $\{15,21,35,143,187,221\}$ shows that six can fail.

The Lean proof uses mathlib’s `Nat.IsSemiprime` and proves the exact threshold in `PrimeProductProofs.sharp_threshold`. The result follows from the 1972 intersection theorem for two-element sets by Abbott, Hanson and Sauer. [Original paper](https://doi.org/10.1016/0097-3165(72)90103-3)

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](lean/Semiprimes.lean) · [Reproduce the checks](lean/)

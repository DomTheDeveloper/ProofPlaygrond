# Fixed Points of a Proper-Divisor Sum

Let $F(n)$ be the sum of $d\,\tau(d)$ over proper positive divisors of $n$. The question is whether 21 is its only positive fixed point. The included certificates rule out every other fixed point having a prime divisor at most 647. The unrestricted question remains open in this project.

[Illustrated paper (PDF, 18 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Lean](lean/) · [Worked examples (Python)](examples.py)

[First certificate release, November 27, 2026](https://github.com/DomTheDeveloper/math/commit/b377835dead07c8c0daf7558af5a3e01db06206f).

If a fixed point has least prime 653, the exponent of 653 must be 1, 8, 13, 28, 33, or 81. Two exact searches excluded all other exponents. These six cases and larger least primes remain open. [November 28 partial certificate](https://github.com/DomTheDeveloper/math/blob/44cde901b809800e24d14932fdc371a7626fecd4/problems/divisor-sums/lean/notes/least-prime-653-partial/README.md).

## Inside the paper

- [Factoring the squarefree equation](https://domthedeveloper.com/math/problems/divisor-sums/paper.pdf#page=5) (p. 5)
- [Three coordinates of a divisor](https://domthedeveloper.com/math/problems/divisor-sums/paper.pdf#page=6) (p. 6)
- [The six branches still open](https://domthedeveloper.com/math/problems/divisor-sums/paper.pdf#page=18) (p. 18)

Run `python3 examples.py` from this directory to reproduce the finite examples.

# A Shortest-Path Tree of the Rationals

Start at zero and repeatedly add one or take the negative reciprocal of a nonzero value. A canonical tree describes the first generation in which a reachable rational occurs. For the level sizes $a_n$, the resulting recurrence is $a_n=a_{n-1}+a_{n-3}$ for $n\ge4$.

[Illustrated paper (PDF, 18 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Lean](lean/) · [Worked examples (Python)](examples.py)

[Original recurrence proof, July 23, 2026](https://github.com/DomTheDeveloper/formal-conjectures/commit/72d2906000d77bb4d2d1c5bd5f93211f3876ee44).

The Lean source proves shortest depth and the constructor-count recurrence. Identifying the scalar count with the cardinality of the rational first-appearance level is the remaining formal step.

## Inside the paper

- [From the transition matrix to a recurrence](https://domthedeveloper.com/math/problems/rational-tree/paper.pdf#page=5) (p. 5)
- [A trajectory of state populations](https://domthedeveloper.com/math/problems/rational-tree/paper.pdf#page=7) (p. 7)
- [A check at depth seventeen](https://domthedeveloper.com/math/problems/rational-tree/paper.pdf#page=18) (p. 18)

Run `python3 examples.py` from this directory to reproduce the finite examples.

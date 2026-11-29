# A Shortest-Path Tree of the Rationals

Start at zero and repeatedly add one or take the negative reciprocal of a nonzero value. A canonical tree describes the first generation in which a reachable rational occurs. For the level sizes $a_n$, the resulting recurrence is $a_n=a_{n-1}+a_{n-3}$ for $n\ge4$.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean](lean/)

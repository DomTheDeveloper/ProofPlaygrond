# Spanning-Tree Leaves and Local Independence

For a finite connected simple graph, how does the largest leaf count of a spanning tree depend on independence inside vertex neighborhoods? If the average local independence number is $\bar\lambda$, the maximum leaf count is at least $2(\bar\lambda-1)$. Cycles of length at least four attain equality.

[Illustrated paper (PDF, 18 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Lean](lean/) · [Worked examples (Python)](examples.py)

[First theorem assembly, July 22, 2026](https://github.com/DomTheDeveloper/formal-conjectures/commit/1ef92e7bdcfc0669cb9bcc6bcb7a0f8093c4ce10).

The first theorem assembly dates to July 22. The packaged proof passed its audit on July 23. Wang, Dai and Tong submitted a proof on July 27.

## Inside the paper

- [Summing the directed incidences](https://domthedeveloper.com/math/problems/tree-leaves/paper.pdf#page=5) (p. 5)
- [Building and extending a double star](https://domthedeveloper.com/math/problems/tree-leaves/paper.pdf#page=6) (p. 6)
- [A regular bipartite equality case](https://domthedeveloper.com/math/problems/tree-leaves/paper.pdf#page=17) (p. 17)

Run `python3 examples.py` from this directory to reproduce the finite examples.

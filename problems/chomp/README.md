# Three Opening Bites in Chomp

On a 10 by 42 Chomp board, Jaideep Sai Padhi identified three winning opening bites. The local Lean reduction proves that the three bites are legal and distinct. Certifying a loss for the next player at each resulting position would complete this route to a kernel proof.

[Illustrated paper (PDF, 18 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Lean](lean/) · [Worked examples (Python)](examples.py)

[Original reduction, July 23, 2026](https://github.com/DomTheDeveloper/formal-conjectures/commit/5e3e3cefa5abf2f2727bd12454617e03d3a5a14a).

## Inside the paper

- [A well-founded outcome recurrence](https://domthedeveloper.com/math/problems/chomp/paper.pdf#page=4) (p. 4)
- [Three-row states in three dimensions](https://domthedeveloper.com/math/problems/chomp/paper.pdf#page=7) (p. 7)
- [The bite at row five](https://domthedeveloper.com/math/problems/chomp/paper.pdf#page=16) (p. 16)

Run `python3 examples.py` from this directory to reproduce the finite examples.

# Contacts on the Honeycomb Lattice

Choose $2n$ vertices of the honeycomb lattice. How many edges can have both endpoints among the chosen vertices? For $n\ge1$, the maximum is $3n-\lceil\sqrt{3n}\rceil$. A boundary estimate gives the upper bound, and a family of finite patches attains it.

[Illustrated paper (PDF, 18 pages)](paper.pdf) · [LaTeX source](paper.tex) · [Lean](lean/) · [Worked examples (Python)](examples.py)

[Original theorem source, July 22, 2026](https://github.com/DomTheDeveloper/formal-conjectures/commit/74126a841421ca6b5a54adb7d99b41d92e057366).

The even-case formula follows from the bond count of Mainini and Stefanelli. The terminal Lean source contains the upper bound and an explicit attaining construction.

## Inside the paper

- [How three row counts bound area](https://domthedeveloper.com/math/problems/honeycomb/paper.pdf#page=5) (p. 5)
- [A lifted view of the diagonal rows](https://domthedeveloper.com/math/problems/honeycomb/paper.pdf#page=6) (p. 6)
- [A second corner regime](https://domthedeveloper.com/math/problems/honeycomb/paper.pdf#page=18) (p. 18)

Run `python3 examples.py` from this directory to reproduce the finite examples.

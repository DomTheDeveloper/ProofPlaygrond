# The twelve-prime classification

Dom the Developer

Wall’s 1975 example is the unique unitary perfect number with exactly twelve distinct prime factors. The theorem allows arbitrary prime bases and exponents. Its computer-assisted proof is in the [paper](paper.pdf), with [TeX source](paper.tex).

Run the following from this directory with Python 3.10 or newer and SymPy. Keep Python assertions enabled. No network access is needed.

```sh
python verify.py
```

| Pass | Verified output |
| --- | --- |
| All exponents at least 768 | 348 states, every branch excluded |
| Exponents 10 through 767 | 1,602,348 ordered states and 53,336 large-component states, only 18 survives |
| Exponent 18, independent search | 94,381 states and one solution |
| Product of the twelve components | 146361946186458562560000 |

The first pass in [upper.py](upper.py) uses integer arithmetic and trial division. The finite-range [verifier](verify.py) treats a budget limit or undecided branch as a surviving exponent. A separate [fixed-exponent search](wall_exponent.py) determines every solution in that surviving case. The top-level command also checks that all five known unitary perfect numbers survive the screening at their respective component counts. SymPy 1.14.0 and Python 3.12 were used for the recorded run.
 
The [Lean file](ResidualGap.lean) checks inverse-gap monotonicity, propagation, rounding, positivity, and Wall’s explicit product identity. The full classification is verified by the Python searches. Erdős #1052 asks whether there are finitely many unitary perfect numbers across all component counts.

Each line of [split_hints.txt](split_hints.txt) begins with an exponent and lists optional divisors of its even component’s successor. The verifier checks divisibility and uses gcd to produce pairwise coprime groups. It permits composite or incompletely split groups. The divisors were derived from the [Cunningham Project](https://homes.cerias.purdue.edu/~ssw/cun/) and [Chai Wah Wu’s machine-readable table](https://github.com/postvakje/Reformatted-Cunningham-Project-tables).

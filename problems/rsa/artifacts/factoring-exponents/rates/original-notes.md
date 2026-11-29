# How quickly does the factoring exponent vanish?

The four Lean files extend Isaac Rudich and Louis-Martin Rousseau's uniform deterministic factoring program at commit
[c91cc3f4947caca8977e81a5d14244f73b5ae2b1](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/c91cc3f4947caca8977e81a5d14244f73b5ae2b1).
The upstream machine computes the least prime factor of every integer. For a semiprime, dividing by this output recovers its other factor.

## Main bound

For an input of $b$ binary digits, one finite-alphabet deterministic machine computes the least prime factor within

$$
2^{O(b/(\ln b)^\gamma)},\qquad \gamma=\frac{\ln(12/11)}{\ln 16}=0.03138272052\ldots
$$

The directly machine-checked statement uses the actual discrete round count $r(b)$. It bounds the base-two integer logarithm of the factoring machine's time by $C(1+(11/12)^{r(b)}b)$ beyond the first positive-round threshold. Its $C$ is independent of the input. The exact identities for the schedule give $r(b)=\ln\ln b/\ln16+O(1)$ by taking ordinary logarithms. The finite number of smaller bit lengths can be absorbed into an asymptotic upper bound.

The two-sided width estimate for the original program is $\Theta(b/(\ln b)^\gamma)$. Its literal terminal sum enumerates two raised to this quantity in a single evaluation. Getting polynomially many terms would require width $O(\ln b)$. With a runtime written as $N^{e(N)}$, polynomial time in the input length means $e(N)=O(\ln\ln N/\ln N)$.

## Lean declarations

| File | Declarations and scope |
| --- | --- |
| FactoringConvergence.lean | `oneStepNat` includes both floor divisions. `leadingEnvelope` bounds the product of slopes. `sixthAtTwentyOne` checks the adjacent sixth thresholds. `terminalInBits` bounds the actual terminal width above and below. `chainExponent` bounds each recursive stage. `groupClosed`, `roundThreshold` and `terminal2048` give exact schedule and instance checks. |
| FactoringCost.lean | `chargedRate` bounds the combined top-level cost, recursive maximum and bookkeeping exponent by $136000(11/12)^{r(b)}b$ whenever the round count is positive. |
| MachineRate.lean | `quantitativeFactoring` connects the bounds to one finite-alphabet factoring machine, through the upstream driver, compiler and simulation. |
| LeafSupport.lean | `terminalEdgeSum` gives the exact weighted sum over independent, undirected edges of a clique. `peakUpdate48` verifies the maximum of 599 labels in an update when there are 48 vertices. |

The natural-log asymptotic simplification and the cut algorithm's induction appear in the research note. The alternative cut evaluator is implemented in Python and checked by exhaustive comparisons on small instances. It is separate from the compiled machine to which the Lean time bound applies. The Python tests perform no large-number factorization.

## Reproduce the checks

With Python 3.10 or newer, `python3 check_counts.py` runs the numerical certificates and terminal-sum tests using only the standard library. It checks the table thresholds by exact rational inequalities. Only the displayed decimal approximations use rounded arithmetic.

With Git and Lean's `elan` toolchain manager installed, build the pinned upstream project first. The checked project uses Lean 4.35.0 and Mathlib 4.35.0.

```bash
git clone https://github.com/IsaacRudich/SubexponentialDeterministicFactoring.git
cd SubexponentialDeterministicFactoring
git checkout c91cc3f4947caca8977e81a5d14244f73b5ae2b1
lake exe cache get
lake build Solution
bash /absolute/path/to/extracted/archive/verify.sh "$PWD"
```

`verify.sh` checks all four modules using a fresh temporary output directory and then runs the Python comparisons. `verification.txt` records the output of this exact script. All printed dependencies of the added theorems are among `propext`, `Classical.choice` and `Quot.sound`.

## Sources and attribution

- Isaac Rudich and Louis-Martin Rousseau, *Deterministic Factoring in Time $N^{o(1)}$*. [Preprint](https://hexagonmath.org/2610.00600v1)
- Joseph Shunia, *An Improved Subexponential Bound for Deterministic Integer Factorization*. [Preprint](https://hexagonmath.org/2610.00711v1)
- Cogentic, *Unconditional Deterministic Subexponential Integer Factoring and Quadratic Nonresidue Construction*. [Preprint and statement of Theorem 1.1](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/deterministic_factoring_l34)

The machine and its compiler are the work of Rudich and Rousseau's project. Parts of the Lean machine instantiation and symmetric-array reasoning adapt their public proofs. The upstream Apache 2.0 license is included as `LICENSE-upstream.txt`.

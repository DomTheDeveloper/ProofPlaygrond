# Checking the seven-semiprime theorem

The project pins Lean and mathlib to v4.35.0. Run these commands from this directory.

```sh
lake exe cache get Mathlib.NumberTheory.AlmostPrime Mathlib.Data.Finset.Card
lake --wfail build Semiprimes
lake env lean Audit.lean
lake env leanchecker --verbose Semiprimes
```

`PrimeProductProofs.seven_semiprimes_including_squares` gives the upper bound using mathlib’s `Nat.IsSemiprime`. `PrimeProductProofs.six_example_sharp` verifies the six-element counterexample. `PrimeProductProofs.sharp_threshold` expresses optimality as an `IsLeast` statement.

The axiom audit for the threshold, its witnesses and the classification reports only `propext`, `Classical.choice` and `Quot.sound`.

`PrimeProductProofs.six_obstruction_iff` proves that a six-element set of semiprimes has no equal-gcd triple exactly when it is the union of two prime triangles with coprime cross terms. The proof includes prime squares in the input.

[Passing build, axiom reports and kernel replay](https://github.com/DomTheDeveloper/math-playground/actions/runs/46218938332)

[Proof](Semiprimes.lean) · [Axiom checks](Audit.lean)

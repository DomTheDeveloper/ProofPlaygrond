# Machine-checked statements

Use Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. Place the source files in the current directory of a mathlib project at the pinned revision. From that directory:

```sh
lake env sh -ec '
  export LEAN_PATH="$PWD:$LEAN_PATH"
  for m in Separator ResidueMenus SmoothCheckpoint FareyCells
  do
    lean -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker --verbose "$m"
  done
'
```

- **Separator.lean** contains the published arithmetic proof that a finite stream yields a proper gcd exactly when some input has a proper gcd.
- **ResidueMenus.lean** proves the prime-local condition for a difference to split a semiprime, the proper-gcd criterion for a menu of paired marks, the weighted-square certificate, and congruences for the public affine exponent at a true weighted sum. The public slope classification is checked in `harvey_public_route`. The construction can use integer square root for its candidate weighted sums.
- **SmoothCheckpoint.lean** proves that for two local group elements of coprime orders, if a sequence of prime-power blocks sends a nonidentity pair to the identity pair, some preceding checkpoint has exactly one identity component. It also gives the exact divisibility criterion for separation after any public exponent.

The complete fifth-root runtime, analytic counting/density estimates, finite-field sampling assumptions and measured Python behavior are documented separately in the report and theorem notes.

ResidueMenus and SmoothCheckpoint each compiled with warnings treated as errors and passed a separate kernel replay with leanchecker. Their checked source hashes are recorded in the distribution manifest.

**FareyCells.lean** checks three exact identities used by the addendum. Cross multiplication factors the difference of two rational endpoint heights, determinant one gives the two unit differences at the mediant, and the weighted-sum discriminant is a square at a true tuple. The module compiled with warnings treated as errors in Lean 4.33.1. The coverage measure and asymptotic lower bound are written proofs in the addendum.

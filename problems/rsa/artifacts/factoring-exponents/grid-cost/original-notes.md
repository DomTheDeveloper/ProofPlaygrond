# A smaller grid for deterministic factoring

This release modifies the pinned Rudich–Rousseau factoring machine, proves an explicit bound on its actual time for every binary input length, and gives a matching order of growth for the coordinate count of its literal terminal sum.

For a bit length b and γ = ln(12/11) / ln 12, the theorem **allLengths** gives one finite-alphabet deterministic factoring machine and one positive constant C with

    T(b) ≤ 2^[C(1+b)/(1+ln(1+b))^γ]        for every b ≥ 0.

The input and output use the upstream binary encodings. The function computed is Nat.minFac. For a product of two primes, dividing by the returned divisor gives the other factor. Constants in the time bound are existential. At 2,048 bits the literal terminal sum still has 2^90,192,961,866,240 indices.

## Files and verification scope

| File | Content |
| --- | --- |
| driver.patch | Counts one failure event per unordered color pair, proves the sixth-power grid suffices, and changes the mathematical and executable grid parameters throughout the driver, cost proofs and compiler interface. |
| FactoringConvergence.lean | Per-level contraction, closed form of the group schedule, both terminal-width bounds, and exact 2,048-bit coordinates. |
| FactoringCost.lean and MachineRate.lean | Cost charges for the entire recursion and quantitative time on the compiled deterministic machine. |
| SharpLog.lean and InputRate.lean | Exact rounding loss, the width sandwich, and the all-length running-time theorem with the recursion depth eliminated. |
| GridBarrier.lean | A general lower bound for explicit enumeration across all schedules that at least square the group count and retain at least 11/12 of the leading width each round. |
| AbundanceDirection.lean | For an integer m coprime to a product N of distinct primes, a calibrated abundance query at mN yields a comparison with the hidden sum p+q. The theorem assumes the stated inequalities on m. A fixed-length search recovers p+q in exactly b divisor-sum comparisons, and the discriminant gives the exact gap. Combined with Theorem 1.2 of Shunia (25 November), this gives at most b abundance queries on O(b²)-bit inputs. The paper supplies the reduction from a comparison to an oracle query. |
| check_counts.py | Independently reproduces the exact terminal-coordinate counts, first-round thresholds, and finite checks of the dependent moment inequality. |
| Factoring-Grid-Refinement.pdf | Mathematical note. The stronger grid of order K⁴ log K is proved on paper. Its proposed machine-rate exponent has a separate implementation and verification obligation. |
| verification.txt | Build, axiom audit and exact arithmetic output for this release. |

For a concrete comparison, take N = 77. With m = 2 and t = 24, σ(m) = 3, and 306 ≤ 308 < 309. The integer 154 is deficient, giving p+q ≤ 24. With m = 4 and t = 10, σ(m) = 7, and 616 ≤ 616 < 623. The integer 308 is abundant, giving p+q > 10. The true sum is 18. Computing abundance for arbitrary queried integers remains the substantive algorithmic step.

## Replay

Use Lean 4.35.0, the pinned project and its locked Mathlib version. These commands use a new checkout. Set PROOF_DIR to the absolute path of the unpacked release before entering it.

```bash
PROOF_DIR="$PWD"
git clone https://github.com/IsaacRudich/SubexponentialDeterministicFactoring.git rr-verify
cd rr-verify
git checkout --detach c91cc3f4947caca8977e81a5d14244f73b5ae2b1
git apply "$PROOF_DIR/driver.patch"
bash "$PROOF_DIR/verify.sh" "$PWD"
```

The verifier checks the patch against the pinned commit and builds Solution. It creates a temporary directory for freshly checked extension modules and compares each named theorem's axiom list with Lean's ordinary foundational axioms. Mathlib's real-power and arithmetic-function modules are also needed. The verifier builds these if they are absent. MATHLIB_OLEAN_DIR may name an existing compiled Mathlib search directory from the identical pinned revision and toolchain.

## Attribution and literature

The upstream factoring program, proofs, and compiler are by Isaac Rudich and Louis-Martin Rousseau. Their original statement is a deterministic term of order N raised to o(1). The earlier quantitative analysis used a grid of size 3K⁸ and the denominator ln 16 in γ. The extension files here adapt that earlier analysis to the revised program. The included Apache 2.0 license is from the pinned upstream repository.

- [Rudich and Rousseau, pinned formalization](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/c91cc3f4947caca8977e81a5d14244f73b5ae2b1)
- [Gavinsky, Lovett, Saks and Srinivasan, A Tail Bound for Read-k Families of Functions](https://arxiv.org/abs/1205.1478)
- [Shunia, An Improved Subexponential Bound for Deterministic Integer Factorization](https://hexagonmath.org/2610.00711v1)
- [Shunia, Deterministic integer factorization from abundance decisions](https://arxiv.org/abs/2611.34242)

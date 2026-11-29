# Sharp LCM equality and the Erdős 535 capacity

This companion project uses Lean 4.35.0 and mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. From this directory run the following commands.

```sh
lake exe cache get
lake build
lake env lean AuditSupplement.lean
```

The Lake configuration reads the block construction and analytic transfer directly from the parent directory. Keep that directory when checking out this package.

- `Equality.lean` proves both extremal classifications for a constant pairwise LCM.
- `GraphBudget.lean` proves the numerical edge bound from a Tutte–Berge certificate and both parity evaluations.
- `CapacityCounting.lean` derives the finite prime-layer count for an arbitrary monotone rank cap. The small-prime coding argument adapts Kenta Kitamura’s Apache-licensed formalization.
- `Capacity.lean` proves the sharp normalized upper estimate, the majorant limit, and the common-limit theorem from the block and finite-family estimates.
- `CapacityBridge.lean` proves the squarefree lower estimate using the original block construction and mathlib’s Chebyshev theorem.
- `CapacityRanks.lean` identifies the supremum with the rank-maxima formula, proves the rank-one maximum, and specializes the exact statement of the published uniform-family theorem to the two limits.

The fixed-petal sunflower theorem has its own Lean project on version 4.34.1. The final adapter takes the universe-zero statement of that theorem as an argument. [Published declaration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Sunflower/FixedBase.lean) · [Paper](../../../../papers/gcd-sunflowers/paper.pdf) · [Evidence](../../../../artifacts/gcd-sunflowers/README.md)

The one-theorem file [WithFixedBase.lean](published/WithFixedBase.lean) records the direct upstream application for a common-toolchain build. The local audit covers the higher-order adapter with the upstream declaration as an explicit parameter. A joint build of the pinned upstream project and this file has not been run.

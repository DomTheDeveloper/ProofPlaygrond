# Lean proofs for When One Block Contains a Shortest Vector

The project pins Lean 4.35.0 and a matching mathlib commit. From this directory, run

```sh
lake exe cache get
lake build
```

| Paper | Lean file | Checked result |
| --- | --- | --- |
| §§1–2 | [Blocks](LatticeSupport/Blocks.lean) | Summing the contributions of occupied blocks, certifying the exact minimum from a support threshold, and bounding the support of a strict competitor. |
| §§3–4 | [Descent](LatticeSupport/Descent.lean) | The ideal containment given its ramification hypothesis, the additive step that assembles the lifts, and the closed form for the rank-dependent constant. |
| §5 | [Contraction](LatticeSupport/Contraction.lean) | An attained minimum in a coordinate array follows from its projection and single-block sections when every projected vector lifts into the base at at most twice its energy. |
| §6 (rational base) | [RationalBase](LatticeSupport/RationalBase.lean) | For every power-of-two degree at least two, the exact minimum of the integral polynomial coefficient model is 1, 2, or 4 according to the valuation regime. The proof gives an attaining polynomial in every case and quantifies over all competitors. |
| §§5, 7 | [Metric](LatticeSupport/Metric.lean) | The exact norm-product identities for multiplication by a unit phase and by one plus a square root of minus one. |
| §5 | [Gaussian](LatticeSupport/Gaussian.lean) | For every nonzero Gaussian generator, its squared norm is the least energy of a nonzero multiple and equals its multiplication determinant. |
| §§5–6 | [RankOne](LatticeSupport/RankOne.lean) | Binary divisibility and the two- and four-coordinate weight bounds, the disjoint-halves identity, and the numerical minima given the geometric bounds. |
| §7 | [Dense](LatticeSupport/Dense.lean) | Propagation of an integral coordinate leads to a contradiction under the paper’s closeness, recurrence, and antiperiodicity conditions. |
| §9 | [SplitPrime](LatticeSupport/SplitPrime.lean) | For all eight-coordinate integer vectors vanishing at 8 modulo 97, every nonzero vector has squared length at least four. A specific vector attains four. |

The deduction from Galois stability to the projection and contraction ideals, the identification of the binary residue module, and the complexity bounds have written proofs in the [paper](../paper.pdf). The standalone Lean files state the hypotheses used at each formal interface. The finite lower bound in the last row uses Lean kernel reduction.

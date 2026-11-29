# Equal pairwise GCDs and LCMs

[Paper (PDF)](../../papers/gcd-sunflowers/paper.pdf) · [IEEE TeX](../../papers/gcd-sunflowers/paper.tex) · [Markdown](../../papers/gcd-sunflowers/paper.md) · [Lean project](../../lean/projects/gcd-sunflowers/) · [Python verifier](../../code/gcd-sunflowers/verify.py) · [Exact witness data](witnesses.json)

## Results and proof status

| Result | Lean source | Verification or external input |
| --- | --- | --- |
| Seven distinct semiprimes force a GCD triple, including prime squares. A six-member obstruction is exactly two disjoint prime triangles. | [Semiprimes](../../../seven-semiprimes/lean/Semiprimes.lean) | Direct proof, freshly rebuilt and audited on Lean 4.35. |
| Positive integers with exactly or at most $k$ factors have the same attainable obstruction sizes as $k$-uniform set systems. Squarefree products realize every such size. | [Rank](../../lean/projects/gcd-sunflowers/Research/Rank.lean) · [Padding](../../lean/projects/gcd-sunflowers/Research/Padding.lean) | Direct two-way transfer. The number of factors counts multiplicity. |
| Exact semiprime forcing thresholds for every $r\ge3$ and the rank-three threshold of 21 for triples. | [Rank](../../lean/projects/gcd-sunflowers/Research/Rank.lean) · [GraphBudget](../../lean/projects/gcd-sunflowers/supplement/GraphBudget.lean) | The arithmetic reductions assume the classical set-family extrema. The supplement proves the component inequality, the total numerical edge budget from a Tutte–Berge certificate, the parity formulas, and the table for $r=3,\dots,8$. |
| Six- and ten-semiprime witnesses, and twenty squarefree rank-three numbers at most 5,365. | [Seven-semiprime proof](../../../seven-semiprimes/lean/Semiprimes.lean) · [TenSemiprimes](../../lean/projects/gcd-sunflowers/Research/TenSemiprimes.lean) · [TwentyWitness](../../lean/projects/gcd-sunflowers/Research/TwentyWitness.lean) · [Examples](../../lean/projects/gcd-sunflowers/Research/Examples.lean) | Exhaustive finite proofs. Python independently tests the 20, 210, and 1,140 candidate subsets. |
| Strict divisibility chains and arbitrarily many powers of two avoid triples. | [Chains](../../lean/projects/gcd-sunflowers/Research/Chains.lean) | Direct. A bound only on the number of distinct prime divisors is insufficient. |
| Uniform block products, the recursive $10^{(3^t-1)/2}$ construction, and its prime labels. | [GcdBlocks](../../lean/projects/gcd-sunflowers/GcdBlocks.lean) · [Tower](../../lean/projects/gcd-sunflowers/Research/Tower.lean) · [Finite](../../lean/projects/gcd-sunflowers/Research/Finite.lean) | Direct. At depth two there are 10,000 nine-prime products. At depth three there are $10^{13}$ products of 27 primes. |
| Erdős 535 lower coefficients from finite templates, including every $c<\log(10)/2$ for $r=3$ with $c>0$. | [Lower](../../lean/projects/gcd-sunflowers/Research/Lower.lean) · [PrimeSupply](../../lean/projects/gcd-sunflowers/Research/PrimeSupply.lean) · [Main](../../lean/projects/gcd-sunflowers/Research/Main.lean) · [FamilyLower](../../lean/projects/gcd-sunflowers/Research/FamilyLower.lean) · [Upstream statement comparison](../../lean/projects/gcd-sunflowers/CheckStatement.lean) | The recursive coefficient and the general $\max(\log(10)/2,\log(r-1))$ coefficient are unconditional. The rank-two coefficient $\log(g(r))/2$ uses a supplied rank-two extremizer. |
| Both interval counting functions have normalized logarithm tending to $\sigma_r=\sup_{k\ge1}\log H_r(k)/k$. | [Finite counting](../../lean/projects/gcd-sunflowers/supplement/CapacityCounting.lean) · [Analytic upper and limit](../../lean/projects/gcd-sunflowers/supplement/Capacity.lean) · [Squarefree lower bridge](../../lean/projects/gcd-sunflowers/supplement/CapacityBridge.lean) · [Rank maxima and final adapter](../../lean/projects/gcd-sunflowers/supplement/CapacityRanks.lean) | Lean checks the reduction to the exact universe-zero statement of the published fixed-petal theorem. This includes the prime cutoff, the supremum over ranks and the squarefree lower bound. The [direct import](../../lean/projects/gcd-sunflowers/supplement/published/WithFixedBase.lean) has not been built jointly across the two project pins. The numerical value of the supremum is undetermined. |
| Divisor complementation exchanges constant GCD and constant LCM. At most $k+1$ numbers with $\Omega\le k$ can have a common pairwise LCM, and this is sharp. | [Duality](../../lean/projects/gcd-sunflowers/Research/Duality.lean) · [LcmRank](../../lean/projects/gcd-sunflowers/Research/LcmRank.lean) · [LcmSharp](../../lean/projects/gcd-sunflowers/Research/LcmSharp.lean) | Direct, including $k=0$. |
| Complete equality classification for $k\ge1$. At exact rank delete one prime from a product of $k+1$ distinct primes. Mixed ranks admit one further family with the full product of $k$ primes included. | [Equality](../../lean/projects/gcd-sunflowers/supplement/Equality.lean) | Direct proof, freshly rebuilt and audited. |
| Disjoint prime pools provide equal-LCM-free families with exactly factorized harmonic weights and an Erdős 856 lower bound. | [PrimePools](../../lean/projects/gcd-sunflowers/Research/PrimePools.lean) · [Rational example](../../lean/projects/gcd-sunflowers/supplement/CapacityRanks.lean) | Direct. For pools $\{2,3\}$ and $\{5,7\}$ the reciprocal sum is $2/7$. |

## Reproduction

Run these commands from the repository root with Python 3.9 or later.

```sh
python3 problems/rsa/code/gcd-sunflowers/verify.py > /tmp/gcd-sunflower-witnesses.json
diff -u problems/rsa/artifacts/gcd-sunflowers/witnesses.json /tmp/gcd-sunflower-witnesses.json
```

The original project uses Lean 4.33.1. Its [verification receipt](../../lean/projects/gcd-sunflowers/verification.txt) covers the seventeen proof modules, statement comparison and combined audit. The 4.35.0 supplement reuses the parent block-construction and lower-bound sources. Two compatibility adjustments in the block proof leave its statement unchanged. Its fresh [Lake build and axiom audit](supplement-audit.txt) includes the independent seven-semiprime proof. [Rebuild commands](../../lean/projects/gcd-sunflowers/supplement/README.md) · [Declaration locations](declarations.tsv).

## Original records

- [Original block project](history/Erdos-535-blocks-Lean.zip) contains the earlier two-page note, its TeX, block proof, pinned manifest and receipt.
- [Standalone historical proof](history/Erdos-535-general-proof.pdf) preserves the later historical PDF supplied with the capacity argument.
- [Original seventeen-module project](history/Sunflower-GCD-Lean.zip) preserves the exact 4.33.1 files and verification supplied before the companion results. The SHA-256 checksums below identify the original bytes.

See [checksums](SHA256SUMS) and the [paper bibliography](../../papers/gcd-sunflowers/paper.md#sources-and-verification) for provenance. The GitHub targets behind this work include the statements of Erdős problems 535 and 856, the fixed-petal sunflower theorem and the earlier 535 formalization by Kenta Kitamura.

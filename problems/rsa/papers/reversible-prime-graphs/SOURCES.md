# Sources and comparison scope

By Dom the Developer · checked December 2, 2026.

This is a dated source register, not an independent verification of external
factorization runs or every new manuscript. The local proof, Lean audit, and
bounded C++ results have separate verification records.

## Classical foundations and established reference algorithms

| Source | What it supports |
| --- | --- |
| [Shende, Prasad, Markov and Hayes, 2002/2003](https://arxiv.org/abs/quant-ph/0207001) | Every even permutation can be synthesized with NOT/CNOT/Toffoli without temporary storage. This does not guarantee a compact circuit for prime multiplication. |
| [Handbook of Applied Cryptography, Chapter 3](https://cacr.uwaterloo.ca/hac/about/chap3.pdf) | Factoring definitions and trial-division, rho, QS, and NFS reference estimates. |
| [Brent, 1980](https://maths-people.anu.edu.au/~brent/pub/pub051.html) | The Monte Carlo rho improvement and its heuristic arithmetic-operation scale. |
| [Pomerance, A Tale of Two Sieves, 1996](https://math.dartmouth.edu/~carlp/PDF/paper109.pdf) | Primary discussion of quadratic and number-field sieving. |
| [Coppersmith, 1993](https://research.ibm.com/publications/modifications-to-the-number-field-sieve) | Multiple-number-field improvements and reusable precomputation. [Journal version](https://doi.org/10.1007/BF00198464). |
| [Le Gluher, Spaenlehauer and Thome, 2021 revision](https://arxiv.org/abs/2007.02730) | Standard NFS heuristic analysis and the limitations of suppressing its lower-order term in practical predictions. |
| [Shor, 1995/1997](https://arxiv.org/abs/quant-ph/9508027) | Polynomial-time randomized factoring in the quantum model. Classical reversibility alone does not imply this speedup. |

For `L_N[alpha,c] = exp((c+o(1)) (ln N)^alpha (ln ln N)^(1-alpha)`,
standard GNFS has constant `(64/9)^(1/3)`, approximately 1.9230. Theoretical
MNFS has `((92+26 sqrt(13))/27)^(1/3)`, approximately 1.9019. Both are
heuristic asymptotic analyses, not measured wall-clock formulas.

## Recent reported computations

| Primary report | Reported result | Limits of this comparison |
| --- | --- | --- |
| [Eric Lu, Factoring RSA-260, September 9, 2026](https://cognition.com/blog/factoring-rsa-260) | RSA-260 completed September 3 using GPU-adapted CADO-NFS; about 13.5 GPU-years. | Author's computation and resource accounting; not independently rerun here. Dollar and larger-key estimates are not used. |
| [Stephen Weis, RSA-896, September 2026](https://saweis.net/posts/rsa-896) | RSA-896 factored September 19; about ten elapsed days, up to 2,048 GPUs, and about 30 GPU-years with a GPU CADO-NFS port. | Author's report; no claim that we reproduced the timing. The author reports no meaningful asymptotic GNFS improvement. |

These reports supersede RSA-250 as the sole historical benchmark. This register
does not certify that no larger computation has occurred elsewhere. Aggregate
GPU-years, CPU-core-years, and elapsed calendar time are different units.

## Shared-precomputation frontier

[Fan Factories: Multiple Number Fields in Factorization Factories and Batch NFS](https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf),
Google DeepMind working paper, November 5, 2026, reports online
`L_N[1/3,1.7929]` cost with shared preparation `L_N[1/3,1.9230]`.
The paper's Section 4.2 states that **no fan factory has been implemented**.
Runtime claims assume its stated NFS heuristics; quoted concrete-size savings
discard lower-order terms and are not measured speedups. Precomputed storage
and target working memory remain distinct costs. This is a relevant comparison
for a proposal that permits long preparation, not evidence that preparation
may be omitted from accounting.

## Recent deterministic claims and an order-finding correction

[Harvey and Hittmeir, June 2026 revision](https://arxiv.org/html/2601.11131v2)
improve deterministic high-order-element construction. Removing the old
restriction `D >= N^(1/6)` is **not** an `N^(1/6)` general factoring theorem.

[Google Research's November 2026 manuscript page](https://github.com/google-research/google-research/blob/master/cogentic_research_papers/deterministic_factoring_l34/README.md)
reports deterministic `O(exp(3 (ln N)^(3/4)))` bit-operation factoring.
The page states that a complete Lean companion will be released. This register
records the manuscript claim; it does not claim to have checked that companion,
audited the entire mathematical proof, or measured practical performance.

The current publication therefore avoids labeling an older deterministic
`N^(1/5+o(1))` bound as the unqualified December 2026 frontier. Adjudicating every
recent theoretical claim is unnecessary to establish that our explicit
exponential graph has not demonstrated a GNFS advantage.

## Local comparison conclusion

With `n`-bit operand slots, our explicit pair list has
`K_n = binomial(pi(2^n),2)` records and the dense permutation has `4^n` states.
These counts are exact. Their exponential asymptotics follow from the prime
number theorem. Fast retrieval after materializing an index is a valid
time-space tradeoff, but neither the first-answer cost nor the storage has a
competitive bound here. No numerical performance ratio against GNFS is claimed.

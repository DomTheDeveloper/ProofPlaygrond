# Exact compression frontier

By **Dom the Developer**. 2 December 2026.

## New result

The new Lean contribution proves the exact optimum of the existing conditional
collision-family exponent budget. It does not construct the missing compressed
procedure and gives no lower bound on factoring itself.

The four terms are `(N/r)^(1/4)`, `r^theta`, `B`, and `sqrt(N)/(B sqrt(r))`.
Writing `r=N^a`, `B=N^b`, their dominant exponent is

    E(theta,a,b) = max((1-a)/4, theta*a, b, 1/2-b-a/2).

For theta>0, the proofs establish `E >= e=theta/(4theta+1)`, with equality at
exactly `a*=1/(4theta+1)`, `b*=e`. Two independent lower-bound arguments work:
trial plus compression; or compression plus baby length plus collisions.
Leaving either entire subsystem unchanged cannot improve this exponent model.

For c<1/4 the exact requirement is

    e(theta) <= c  iff  theta <= c/(1-4c).

| Compression exponent | Optimal model exponent |
|---:|---:|
| 1 | 1/5 |
| 1/2 | 1/6 |
| 1/4 | 1/8 |
| 1/8 | 1/12 |
| 1/96 | 1/100 |

These are requirements and conditional outcomes, not achieved algorithms.
With a fixed, parameter-independent setup exponent s, the optimum is
`max(s,e(theta))`. Parameter-dependent setup needs a new optimization.
If `E<=e+delta`,

    a* - 4delta <= a <= a* + delta/theta,
    e - delta - delta/(2theta) <= b <= e + delta.

For targets c<=1/8, theta must be at most 2c. A shrinking target therefore
requires a shrinking compression exponent. Uniform construction and hidden
constants remain separate proof obligations.

The algebraic theorem allows every positive theta. An application to the original
conditional factoring proposition retains that proposition's domain 0<theta<=1
and still needs integer rounding and explicit bit-cost refinement.

The [conditional proposition](../problems/rsa/papers/batched-evaluation/frontier_proposition.tex)
requires construction, metadata, collision checks, exceptions and exact recovery
for the complete family. Multiplying supplied terms does not satisfy it.

## Verification

Base: acaabfd1409bcf90bf44e5a94f4832a50a609635, master-project PR #316.
The new Research modules are CompressionFrontier, CompressionStability and
CompressionAudit. The exact fresh outcomes and hashes are recorded under
audit/compression-frontier/. Only those recorded checks are claimed as fresh.

From a checkout containing this contribution, reproduce with the pinned project:

```bash
cd lean
lake exe cache get
lake build Master
lake env lean -DwarningAsError=true Research/CompressionAudit.lean
```

## Retrospective findings

Three overlapping conversation-history searches and a repository/source review
found no established complete general-purpose advantage over NFS. Retrieval does
not guarantee every complete historical chat. Prior assistant claims were treated
as leads and cross-checked against surviving evidence.

The strongest archived general-algorithm refinement is the sixth-power grid in
[InputRate.lean](../problems/rsa/lean/projects/grid-cost/InputRate.lean), building on
the Rudich–Rousseau algorithm and compiler. Its rate is
`2^(C(b+1)/(1+log(b+1))^gamma)` with gamma=0.035015954019, compared with
0.031382720521 for the eighth-power grid. The historical receipt reports 1,947
successful jobs. This audit did not freshly replay that development; later history
reports an eighth-power versus patched-sixth-power dependency mismatch. A fresh
replay must use the exact recorded patch. The read-k gamma=0.041843627361 is a
separate paper-level refinement, not the same checked machine theorem.

The retained 100-case held-out 32-bit benchmark reports these group medians:

| Method | Microseconds |
|---|---:|
| Old boxes, counters disabled | 1911.4475 |
| Affine | 155.4195 |
| Refined trial | 73.015 |
| Parity Fermat | 18.023 |
| Classical wheel | 7.311 |

Affine beats its old graph implementation by 12.299 times but loses to refined
trial on 82 of 100 cases. No GNFS comparison was measured. This experiment's
largest recovery is 4,134,093,077 = 64,817 * 63,781, not the largest input ever
factored by unrelated solvers. Larger backend recoveries and structured 2048-bit
successes need their own scope. The 4096/8192-bit modular-partner experiments
supply an operand and do not recover arbitrary factors from N alone.
[Benchmark source](../problems/rsa/code/reverse-route-speed/README.md).

PN identities, sawtooth comparisons, carry/Pascal decoders, residue counts and
compact graph arithmetic are useful structures. Efficient uniform N-only
selection/evaluation remains the missing step. The fixed-minus-three exponent
(m+1)/(4m+2) tends to 1/4, not zero. Local speedups cannot simply be multiplied.

## Applicable comparisons

Standard GNFS has heuristic L[1/3,1.923] and the multiple-number-field variant
has constant 1.902. A complete N^(1/6) construction could improve the older
deterministic N^(1/5) power benchmark while remaining above the NFS scale.
See [Pomerance](https://math.dartmouth.edu/~carlp/PDF/paper109.pdf) and
[Harvey–Hittmeir](https://arxiv.org/abs/2105.11105).

The Google/Cogentic randomized README advertises L[1/3,105] and promises a
Lean companion. That promise is not a checked build here. KeyBreak's earlier
2.97 and newer advertised constants are external claims; their manuscript
hypotheses must be retained. The 2026 Fan Factories paper claims heuristic
online constant about 1.793 after roughly one GNFS factorization's precomputation;
its Lean scope is finite algebra and feasibility, not the NFS heuristics.
[Cogentic](https://raw.githubusercontent.com/google-research/google-research/master/cogentic_research_papers/integer_factorization/README.md),
[Fan Factories](https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf).

The distinction between model and runtime is essential: optimizing an algorithm's
displayed upper-bound formula does not establish a lower bound on its actual
running time. No factoring impossibility claim follows from these new proofs.

## Paths forward

1. Prove complete implicit-family construction, coverage, exception handling and
   recovery at theta=1/2 or better.
2. Retain setup, order checks, verification and uniform constants. The
   [2026 large-order theorem](https://arxiv.org/html/2601.11131v2) removes the old
   minimum requested-order threshold; powered-base conditions still need proof.
3. Connect the complete algorithm to bit costs, with bounded synthetic controls
   and comparisons against appropriate classical baselines.
4. Replay the sixth-grid theorem with its exact patched dependency before calling
   it freshly integrated. Keep the read-k refinement at its actual proof status.

## Executable integer and sharp sum extension

The follow-up [integer construction report](INTEGER_COMPRESSION_CONSTRUCTION.md)
adds exact integer capacity, a proved minimum-budget constructor, power-only
certificates, a sharp sum constant, and reproducible integer tests. Its
verification records live in `audit/compression-construction/`; the original
frontier receipt remains the record of the earlier 25-theorem contribution.

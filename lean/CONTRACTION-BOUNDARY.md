# Constructive and exact boundaries for contraction supports

By **Dom the Developer**. Research date: **2 December 2026**.

This extends the [frontier audit](FRONTIER-AUDIT.md) with executable finite
constructions, exact surplus formulas, attained bounds, and bounded integer
optimization. The statements concern the numerical support-dimension model.
Identifying that model with matrix ranks and a charged factoring evaluator
remains separate work. No new general factoring runtime bound is asserted.

## Model and preceding result

A label Q is a subset of Fin t. A support S is a finite set of these labels.
Write D=448^t and define

    P_t(S) = (sum over Q in S of 8^t 7^|Q|)
             (sum over Q in S of 8^t 7^(t-|Q|)).

`ContractionCover` proved `D |S|^2 <= P_t(S)` and, for a full cover of the 2^t
labels by m pieces with uniform product cap R, `1792^t <= m^2 R`.
The new work establishes where these bounds are attained and what causes slack.

## Executable constructions

[ContractionConstruction.lean](Research/ContractionConstruction.lean) defines
`layer t w` as the finite cardinality layer

    S_(t,w) = { Q subset of Fin t : |Q|=w }.

The t+1 layers cover every label and satisfy

    |S_(t,w)| = choose(t,w),
    P_t(S_(t,w)) = D choose(t,w)^2,
    sum_w |S_(t,w)| = 2^t.

These definitions enumerate finite sets. Their total explicit output has 2^t
labels; a polynomial number of layer names does not make that enumeration
polynomial in t.

The singleton construction has exactly m=2^t pieces, each with product D. It
attains `m^2 R = 1792^t`. The theorem `universal_bound_le` proves that no larger
numerical lower bound holds for every support family. This is sharpness across
all piece counts, not equality at every prescribed piece count.

## Exact penalty for mixing cardinalities

[ContractionSlack.lean](Research/ContractionSlack.lean) defines

    slack_t(a,b) = 64^t 7^(t-d) (7^d-1)^2,
    d = max(a,b)-min(a,b).

For a,b<=t, the crossed product equals `2D + slack_t(a,b)`. Summing gives

    2 P_t(S) = 2 D |S|^2 + sum_(A in S) sum_(B in S) slack_t(|A|,|B|).

The surplus is zero exactly when a=b. Therefore the local quadratic bound is
an equality exactly when every label in S has the same cardinality. The empty
support is included vacuously. Every mixed support strictly exceeds the bound.
Equivalently, the undoubled surplus is the sum over unordered label pairs.

For t=1 and S={empty,{0}}, P=4096, the quadratic term is 1792, and the surplus
is 2304. A closed Lean computation checks this example directly.

## An attained aggregate-budget optimum

[ContractionBudget.lean](Research/ContractionBudget.lean) permits an integer
budget r_i for each piece under the cap convention `P_t(S_i) <= D r_i^2`.
The local bound forces |S_i|<=r_i; complete coverage then forces

    2^t <= sum_i r_i.

The layer construction chooses r_w=choose(t,w) and attains equality using t+1
supports. [ContractionBoundary.lean](Research/ContractionBoundary.lean) packages
the construction and proves it has minimum aggregate budget among all admissible
finite covering families. This does not establish an optimum for each prescribed
piece count. Interpreting these numerical budgets as operations requires a
separate evaluator theorem.

## Constructively removing overlap

The executable `disjointSupport` construction assigns a label to its first
covering index:

    refined(i) = { Q in support(i) : Q is in no earlier support }.

It preserves the union, produces pairwise disjoint supports, and only removes
labels from each piece. Hence a monotone piece cost cannot increase. The
dimension product is monotone because both of its sums have nonnegative terms.

`cover_iff_disjoint_cover` proves that a Fin m-indexed full cover with cap R
exists exactly when a disjoint one exists with that cap. Empty slots are allowed:
this means at most m nonempty pieces. Overlap provides no advantage for this
particular maximum-product objective. It is not a theorem about arbitrary
algorithms sharing work or constraints.

`unrestricted_cover_cap_iff` also proves that a full cover with uniform cap R
exists iff D<=R when the number of pieces is unrestricted. A nonempty piece
forces the forward implication; singleton supports witness the reverse.

## Sharp low-cap threshold

[ContractionThreshold.lean](Research/ContractionThreshold.lean) proves

    S contains two different cardinalities  =>  7 P_t(S) >= 64D.

Thus `7 P_t(S) < 64D` forces uniform cardinality and consequently exact local
cost `P_t(S)=D |S|^2`. The two-grade estimate uses z=7^d>=7 and

    7(z-1)^2 - 36z = (z-7)(7z-1) >= 0.

Taking a mixed two-label subset and using monotonicity yields the general
support threshold. The t=1 mixed support above attains 7P=64D, so the universal
threshold is sharp. Empty supports satisfy the low-cap conclusion correctly.

## Exhaustive integer evidence

[exhaustive_supports.py](audit/contraction-boundary/exhaustive_supports.py) uses
Python's standard library, arbitrary-precision integers, and exact rational
fractions. It runs no factoring solver. The frozen
[results.json](audit/contraction-boundary/results.json) records:

| Check | Exhaustive domain | Count |
|---|---|---:|
| Every support | t=0,...,4 | 65,814 |
| Every set partition | t=0,...,3 | 4,158 |
| Unordered pair terms | Tested supports | 1,967,897 |
| Local equality supports | Empty included | 124 |
| Mixed supports checked against the stronger candidate | t<=4 | 65,690 |
| Stronger-candidate equality cases | t<=4 | 720 |

The partition generator uses canonical restricted-growth enumeration. Every
partition is checked for coverage, nonempty pieces, disjointness, and uniqueness.
Counts agree with Bell numbers and an independently computed Stirling recurrence.
Each winning witness is recomputed by an independent double sum, without using
the cached product-of-sums cost.

These are exhaustive computations over the stated finite domains. The Python
enumerator has not itself been formally verified in Lean. Combined with the
proved disjointization theorem, the at-most-m partition optima give the computed
optimum values for arbitrary indexed covers at these same parameters. Optimal
partition counts do not count arbitrary indexed or overlapping covers.

### Exact frontier at t=3

Here D=448^3=89,915,392. Each entry is the computed minimum possible maximum
P/D using at most m nonempty pieces.

| Piece budget m | Optimal maximum P/D | Pieces used by chosen witness |
|---:|---:|---:|
| 1 | 262144/343 | 1 |
| 2 | 220/7 | 2 |
| 3 | 135/7 | 3 |
| 4 | 9 | 4 |
| 5 | 9 | 4 |
| 6 | 4 | 6 |
| 7 | 4 | 6 |
| 8 | 1 | 8 |

Five pieces do not improve on four; seven do not improve on six. At four pieces
the unique optimal partition is the cardinality-layer partition. In bit masks,
it is `{0}, {1,2,4}, {3,5,6}, {7}`. At two pieces the unique optimal partition is
`{0,1,2,4}, {3,5,6,7}`.

Every record retains exact gaps and ratios to the earlier 1792^t/m^2 bound,
along with the stronger integer-cardinality bound
`D ceil(2^t/m)^2`. The earlier universal bound is sharp for singletons but has
substantial slack at several fixed piece budgets.

The threshold gives a direct explanation of both plateaus. Below 9D, every
piece is homogeneous and contains at most two labels. The four grade sizes
1,3,3,1 therefore require at least 1+2+2+1=6 pieces. Thus five pieces cannot
beat the 9D cap attained by four layers. Below 4D, every piece is homogeneous
and contains at most one label, requiring all eight singleton pieces. Thus
seven cannot beat the 4D cap attained with six pieces. These finite counting
explanations accompany the computed optima; the full numerical optimality
statements are not presented as Lean-certified enumeration.

## Subsequent all-size formalization of the stronger bound

For a mixed support of size k, the experiment checks

    7(P_t(S)-D k^2) >= 36D(k-1).

All 65,690 tested mixed supports satisfy it. Equality occurs exactly when there
are two adjacent grades and one occurs once, in 720 tested supports. The proposed
general argument counts at least k-1 cross-grade pairs, each contributing at
least 36D/7. The subsequent [rigidity extension](CONTRACTION-RIGIDITY.md) now supplies an
all-size Lean proof of this inequality and an attaining family. It also proves
the exact t=3 two-piece cap independently of enumeration. The four new modules
passed individual checks, while their combined Master integration remains
unverified. The full equality classification, including necessity of the
observed pattern, remains open; finite confirmation is not a universal proof.

## Verification and reproduction

This section records the completed boundary-extension snapshot. It does not
certify later imports, including the rigidity extension described above.

The five new modules are imported by Master. The complete integration receipt
and verifier are in [audit/contraction-boundary](audit/contraction-boundary).
The completed final audit passed for exactly **2,096 public theorem roots**
across **130 modules**, including **46 new public declarations**. All returned
names match the inventory, and the observed axioms are only `propext`,
`Classical.choice`, and `Quot.sound`.

All five new module compilations passed with Lean 4.35.0 and
`-j1 -DwarningAsError=true`. Their exact builder evidence was revalidated and
copied without alteration. Master was freshly compiled, followed by a fresh
complete axiom audit. The 124 unchanged modules from the previous frontier
closure were reused after source/object/dependency validation. External package
caches were reused, not freshly rebuilt. The earlier frontier receipt remains
preserved; no reuse is described as a fresh compilation.

[ConstructionExamples.lean](audit/contraction-boundary/ConstructionExamples.lean)
contains 12 closed `decide` proofs directly exercising the Lean definitions:
zero and out-of-range layers, binomial sizes, integer dimension products, the
sharp mixed threshold, and an overlapping cover's first-owner refinement.
They passed with a [separate receipt](audit/contraction-boundary/examples-verification.json).

From the repository root, reproduce the bounded integer experiment with

```bash
python lean/audit/contraction-boundary/exhaustive_supports.py
```

The deterministic mathematical payload, excluding timing/environment metadata,
has SHA-256 `073b827dd87e64f47058ac19e7a4890b0cd6604610fca0d374fbc9aa66673a6a`.
Elapsed experiment time is not a factoring benchmark.

## Paths forward

1. Complete integrated verification of the now-proved k-dependent mixed bound,
   then prove the full equality classification beyond the attaining family.
2. Characterize the cap-versus-piece-count frontier for larger t, using the
   low-cap uniform-grade theorem to separate regimes.
3. Prove the missing identification with the intended matrix-rank quantities,
   retaining the exact support hypotheses.
4. Connect a construction to an evaluator with enumeration, weighting, padding,
   and bit-operation costs before making a machine-time claim.
5. Use sharpness to identify which model assumption must change for a smaller
   cost. Compressed descriptions alone do not establish cheap evaluation.

# Sharp mixed-support bounds and exact contraction frontiers

By **Dom the Developer**. Research date: **2 December 2026**.

## Results and verification scope

This extension adds **94 public theorem declarations** across five new modules, all imported by Master. A fresh build compiled the complete **141-module** local import closure and audited **2,270 public theorem roots** by exact name. The [verification receipt](audit/contraction-frontier/verification.json) and [replay verifier](audit/contraction-frontier/verify.py) record the evidence and scope.

| Module | New public theorems | Main result |
|---|---:|---|
| ContractionMixed | 12 | Sharp all-size mixed-support bound and complete equality characterization |
| ContractionCapFrontier | 29 | Exact low-cap minimum and executable attaining constructions |
| ContractionThree | 11 | Exact two-piece optimum at t=3 |
| ContractionThreeFull | 23 | Complete cap-versus-piece-count frontier at t=3 |
| ContractionRankBridge | 19 | Exact rank identities and conditional transfer of the support bounds |

An earlier execution-environment failure interrupted integration. Three sources were recovered byte for byte; ContractionMixed and ContractionThree were reconstructed and checked again. The reconstructed Mixed proof uses fewer public helpers, so the delivered count is 94 rather than the earlier development count of 102. All five delivered sources are present at their canonical Research paths and included in the new integration audit. [Source provenance](audit/contraction-frontier/source-provenance.json) records the distinction.

No general factoring algorithm, charged evaluator, or witness for Better.MainConjecture is claimed.

## 1. The sharp mixed-support bound

For a label Q contained in Fin t, write D=448^t, k=|S|, and

\[
P_t(S)=
\left(\sum_{Q\in S}8^t7^{|Q|}\right)
\left(\sum_{Q\in S}8^t7^{t-|Q|}\right).
\]

A grade is a cardinality. A support is mixed if it contains different grades.
The ContractionMixed module proves the all-size theorem

\[
\boxed{7P_t(S)\ge D\bigl(7k^2+36(k-1)\bigr)}
\]

and its equivalent surplus form

\[
7(P_t(S)-Dk^2)\ge36D(k-1).
\]

Equality holds exactly when there are **two adjacent grades and one of those grades occurs once**. The two-label case is included; mixed supports necessarily have at least two labels.

### Why the bound and equality cases hold

For two grades a,b and d=|a-b|, the previously checked pair identity gives the surplus

\[
\operatorname{slack}_t(a,b)=64^t7^{t-d}(7^d-1)^2.
\]

For different grades, set z=7^d>=7. The identity

\[
7(z-1)^2-36z=(z-7)(7z-1)
\]

shows that seven times each cross-grade pair surplus is at least 36D. Equality holds exactly when d=1. Equal-grade pairs contribute zero.

A mixed k-label support has at least k-1 unordered cross-grade pairs. To see the equality structure, group the labels by grade. Merging two nonempty groups strictly reduces the cross-group pair count, so its minimum over at least two groups occurs with two groups. If their sizes are a and k-a, then

\[
a(k-a)-(k-1)=(a-1)(k-a-1)\ge0.
\]

Equality therefore requires two groups, one of size one. The exact support-surplus identity sums the unordered pair terms, giving the displayed inequality. Equality also requires each cross-grade pair to have minimal surplus, hence the two grades must be adjacent. Conversely, that shape has exactly k-1 minimal cross-grade pairs and attains the bound.

This explains the theorem without relying on the earlier bounded partition experiment. The delivered Lean proof counts ordered cross-grade pairs. Tightness forces a row with exactly one cross-grade neighbor, hence a singleton grade; tight pair penalties then force adjacency.

## 2. Exact low-cap frontier for every t

[ContractionCapFrontier.lean](Research/ContractionCapFrontier.lean) supplies both the lower bound and an explicit attaining construction.

Define

\[
M(t,r)=\sum_{w=0}^{t}\left\lceil\frac{\binom tw}{r}\right\rceil.
\]

For every positive integer r<=3, the theorem exact_low_cap_frontier proves

\[
\boxed{\text{A full cover with at most m pieces and cap }Dr^2
\quad\Longleftrightarrow\quad M(t,r)\le m.}
\]

The cover uses Fin m indices, permits empty slots, and allows overlaps. A cap Dr^2 with r<=3 is below the sharp mixed-grade threshold 64D/7, so every nonempty piece has one grade and at most r labels. Each grade must pay its own rounded-up number of pieces, even if the covering supports overlap.

The upper bound is executable. The definitions layerList, blocks, layerBlocks, packedCover, construction, and paddedConstruction enumerate each cardinality layer, split it into blocks of at most r labels, and concatenate the blocks. The proofs establish coverage, exact piece count, and each piece's cap.

The theorem exact_low_cap_plateau proves the whole cap intervals:

| Natural cap R | Exact minimum pieces |
|---|---|
| R<D | No cover |
| D<=R<4D | 2^t |
| 4D<=R<9D | M(t,2) |
| 9D<=R and 7R<64D | M(t,3) |

Direct integer evaluations of the formula are:

| t | Cap D | Cap 4D | Cap 9D |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 2 | 2 | 2 |
| 2 | 4 | 3 | 3 |
| 3 | 8 | 6 | 4 |
| 4 | 16 | 9 | 8 |
| 6 | 64 | 34 | 23 |
| 8 | 256 | 129 | 90 |
| 10 | 1024 | 514 | 344 |

The proved volume floor 2^t<=r*M(t,r) makes the cost scale explicit: fixed capacity still requires exponentially many pieces. The constructor enumerates 2^t labels.

## 3. The complete t=3 frontier

[ContractionThreeFull.lean](Research/ContractionThreeFull.lean) combines [ContractionThree.lean](Research/ContractionThree.lean), the mixed-support bound, and the low-cap frontier. Its main theorem is exact_three_coordinate_frontier:

\[
\operatorname{HasCappedCover}(3,R,m)
\quad\Longleftrightarrow\quad
0<m\ \text{ and }\ \operatorname{optimalCap}(m)\le R.
\]

With D=448^3=89,915,392, the complete classification is:

| Available pieces m | Minimum cap / D | Minimum natural cap |
|---:|---:|---:|
| 0 | Impossible | — |
| 1 | 262144/343 | 68,719,476,736 |
| 2 | 220/7 | 2,825,912,320 |
| 3 | 135/7 | 1,734,082,560 |
| 4 or 5 | 9 | 809,238,528 |
| 6 or 7 | 4 | 359,661,568 |
| At least 8 | 1 | 89,915,392 |

The lower bounds allow arbitrary overlaps and mixed grades.

For two pieces, eight labels force a support with at least four labels. No grade at t=3 has more than three, so that support is mixed. The sharp mixed bound forces the 220D/7 cap. The groups of grades {0,1} and {2,3} attain it.

For three pieces, a cap below 135D/7 would force every mixed support to have at most two labels and every homogeneous support at most three. A piece containing the empty or full label has at most two. If different pieces contain those extremes, the total capacity is at most 2+2+3=7. If the same piece contains both, their pair cost already exceeds the proposed cap. Both alternatives contradict a cover of all eight labels.

The three-piece upper construction is

\[
\{\varnothing,\{0\},\{1\}\},\quad
\{\{2\},\{0,1\}\},\quad
\{\{0,2\},\{1,2\},\{0,1,2\}\}.
\]

The two triples have the adjacent-grade singleton shape and attain 135D/7; the middle pair costs less. The low-cap plateaus, singleton floor, and full-support one-piece cost complete the table. The Python partition enumerator is not a premise of these Lean proofs.

## 4. Conditional bridge to actual matrix ranks

[ContractionRankBridge.lean](Research/ContractionRankBridge.lean) connects the numerical support bounds to matrix ranks under an explicit structural certificate.

Its rank proofs work over any field under an explicit certificate. TernaryTensor and TernarySpectralCertificate specialize them to the intended field F_3. The model has t full three-bit blocks and two physical cuts of one tensor T(x,y,u,v): (x,y)|(v,u), and (x,u)|(v,y).

A mode has one eight-valued key per block, an active subset Q, and one of seven nonzero frequencies at every active position. An explicit equivalence identifies these with 64^t raw coordinates. The fiber at Q contains exactly 8^t*7^|Q| modes.

For coefficients a_Q with nonzero support S, the certificate provides a common basis V, a left inverse W with WV=I, and

\[
T_{\rm row}=V\operatorname{diag}(a_Q)V^{\mathsf T},\qquad
T_{\rm col}=V\operatorname{diag}(a_{Q^c})V^{\mathsf T}.
\]

These are congruence factorizations; an eigenvalue formulation must also account for the normalization of V. The certificate assumes these concrete identities, not the rank formulas. The module derives

\[
\operatorname{rank}(T_{\rm row})=\sum_{Q\in S}8^t7^{|Q|},
\qquad
\operatorname{rank}(T_{\rm col})=\sum_{Q\in S}8^t7^{t-|Q|}.
\]

Their product is exactly P_t(S). The sharp mixed bound and equality cases transfer under the same certificate. The cover theorem also retains an explicit coefficient-support-covering hypothesis.

The archived signed-octonion construction has not been instantiated in this certificate. That requires its coordinate reindexing, basis inverse, and both arbitrary-coefficient flattening identities. The archived degree-grouped generating identity alone does not discharge those steps. Partial final blocks retain an upper bound rather than these exact full-block ranks. Matrix rank is not identified with operation count or factoring time.

## 5. Verification and reproduction

The final audit freshly compiled all 141 project modules in the Master closure with Lean 4.35.0 and `-j1 -DwarningAsError=true`. No project object cache was reused. It generated an axiom query for each of 2,270 public theorem names and checked the exact returned name set and count. The only observed axioms were `propext`, `Classical.choice`, and `Quot.sound`.

The 94 new public theorem declarations comprise 12 + 29 + 11 + 23 + 19 across the five modules. Private helper lemmas are excluded from that count. Source and output-object hashes were rechecked after the audit. The source scan excludes proof holes, custom axioms, `native_decide`, unsafe declarations, and the listed kernel-bypass constructs.

The compiler binary, dependency configuration, and unchanged theorem-inventory helper are pinned by SHA-256. External package revisions match lake-manifest.json, including mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. Those external compiled package caches were reused; this audit does not independently rebuild or recertify mathlib or the other packages.

To replay with the pinned Linux toolchain and populated package caches:

```sh
python3 audit/contraction-frontier/verify.py \
  --lean /path/to/lean-4.35.0-linux/bin/lean \
  --packages .lake/packages \
  --build /tmp/contraction-frontier-fresh
```

Run from the lean directory and choose a build path that does not already exist. The verifier retains each attempt, its logs, exact theorem inventory, source hashes, object hashes, and final result under audit/contraction-frontier. It checks the baseline inventory against the recorded pinned source hashes; the separate source-provenance record describes the initial remote Git-blob comparison.

The initial interrupted integration attempts are not treated as successful audits. The passing final run validates the complete restored and reconstructed source set. The repository's manual-only workflow policy is unchanged; no remote CI audit is claimed.

## Paths forward

1. Extend the exact cap-versus-piece-count classification beyond t=3, especially across the first mixed-grade regime.
2. Instantiate the simultaneous spectral certificate for the intended signed-octonion crossing, including its scalar-normalized inverse and both arbitrary-coefficient cut identities.
3. Prove coefficient-support coverage for a concrete decomposition in coherent coordinates, then provide an evaluator and complete machine-cost accounting before making a factoring-runtime claim.

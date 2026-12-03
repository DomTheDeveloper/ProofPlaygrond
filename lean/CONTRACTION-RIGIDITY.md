# Sharp mixing penalties and rigid optimal contraction covers

By **Dom the Developer**. Research date: **2 December 2026**.

Four new Lean modules prove a size-dependent mixing penalty, the structure and
minimum piece count of an optimal-budget cover, sharp integer-budget gaps, and
the exact two-piece cap at three coordinates. They contribute **41 public
theorem declarations**, including helper lemmas and exact closed examples.

**Verification status:** all four modules compiled individually with the pinned
Lean toolchain and warnings treated as errors. Both attempted combined Master
builds were externally terminated before completion. The full current Master
integration and its complete axiom audit therefore remain **unverified**.
See the [transcribed verification summary](audit/rigidity/verification-summary.json).

The statements concern the explicit finite numerical support model. They
establish no general factoring runtime improvement. Matrix-rank identification
and a charged evaluator remain separate obligations.

## 1. Model and preceding results

A label is a subset Q of Fin t. Its grade is its cardinality. For a finite
support S of labels, write

```text
D = 448^t
rowWeight(Q) = 8^t * 7^|Q|
colWeight(Q) = 8^t * 7^(t-|Q|)
P_t(S) = (sum over Q in S of rowWeight(Q))
         * (sum over Q in S of colWeight(Q)).
```

A support is mixed when it contains labels of different grades. The earlier
[boundary results](CONTRACTION-BOUNDARY.md) prove

```text
P_t(S) >= D * |S|^2,
2 P_t(S) = 2 D |S|^2 + sum over ordered pairs in S of pairSlack,
pairSlack >= 0, with equality exactly for equal grades.
```

The earlier uniform-cap cover bound is `1792^t <= m^2 R`. Integer budgets
r_i satisfy `P_t(S_i) <= D r_i^2`; every full cover has total budget at least
`2^t`, attained by the t+1 cardinality layers.

## 2. The all-size mixing penalty

[ContractionMixedBound.lean](Research/ContractionMixedBound.lean) proves, for
every mixed support of size k,

\[
7P_t(S)\;\ge\;448^t\bigl(7k^2+36(k-1)\bigr).
\]

This replaces the previous bounded experimental evidence with a universal Lean
theorem. Since a mixed support has k>=2, the natural-number subtraction k-1
has its ordinary integer meaning here.

The proof counts cross-grade pairs. Split off one grade class of size a and
let the remaining b labels form its complement. Both a and b are positive.
The ordered cross-grade count is at least

```text
2ab >= 2(a+b-1) = 2(k-1).
```

Every unequal-grade ordered pair has `7 * pairSlack >= 36D`. Summing these
contributions and using the exact surplus identity gives the displayed bound.
The proof works for every t and every finite support, without enumeration.

### Attainment and its exact scope

The explicit family `attainingSupport t` consists of the empty label and all
singleton labels. It has cardinality t+1, is mixed for t>0, and satisfies

\[
7P_t(S_t)=448^t\bigl(7(t+1)^2+36t\bigr).
\]

Thus the bound is attained at every cardinality k>=2 by taking t=k-1.
This proves sharpness across that family. It does not assert attainment for
every separately prescribed pair (t,k), nor classify all equality supports.

## 3. Rigidity at the minimum aggregate budget

[ContractionRigidity.lean](Research/ContractionRigidity.lean) considers an
arbitrary finite indexed full cover with integer caps
`P_t(S_i) <= D r_i^2`. If its aggregate budget equals `2^t`, then:

- Each individual budget is tight: `r_i = |S_i|`.
- Every support is homogeneous: all its labels have the same grade.
- Distinct listed supports are pairwise disjoint.
- At least t+1 listed supports are nonempty.

The proof starts from

\[
2^t\le\sum_i |S_i|\le\sum_i r_i=2^t.
\]

Equality throughout makes every local cardinality bound tight and prevents
overlap. The equality case of the local quadratic bound forces each support
to be homogeneous. Every grade from 0 through t occurs among the labels, so
covering all grades requires at least t+1 nonempty homogeneous supports.

The layer construction attains both budget `2^t` and piece count t+1.
`minimum_optimal_piece_count` packages the conclusion as

```lean
IsLeast {m : ℕ | OptimalPieceCount t m} (t + 1)
```

The theorem includes t=0. Empty listed supports are allowed in the general
formulation; they do not avoid the lower bound on nonempty supports.
Optimal covers may refine a cardinality layer into smaller homogeneous pieces;
the theorem does not say every optimal cover is the full-layer partition.

This identifies the least piece count at the global aggregate-budget optimum.
It does not solve the optimum aggregate budget for every fixed piece count.

## 4. Sharp integer penalties

[ContractionIntegerGap.lean](Research/ContractionIntegerGap.lean) strengthens
the first strict-budget consequence of rigidity. For a mixed support of
cardinality k with `P_t(S) <= D r^2`, it proves

\[r\ge k+2.\]

If k>=9, it proves the stronger conclusion

\[r\ge k+3.\]

After cancelling the positive factor D, the mixed bound gives

```text
7r^2 >= 7k^2 + 36(k-1).
```

The supposition r<=k+1 would imply `22k <= 43`, contradicting k>=2.
The supposition r<=k+2 would imply k<=8. These are integer obstructions,
not merely a strict real-valued inequality.

If a full cover has fewer than t+1 listed pieces, some piece must be mixed.
Combining its two-unit excess with coverage proves

\[
\#\text{pieces}<t+1\quad\Longrightarrow\quad\sum_i r_i\ge2^t+2.
\]

The uniform additive two is sharp: at t=1 the full label set can be covered
by one piece with budget 4, and `4 = 2^1 + 2`. Here P=4096 and the budget cap
is `448 * 4^2 = 7168`; the integer budget gap, rather than that product cap,
is what the witness attains. Sharpness at t=1 does not establish attainment
for every t or prescribed piece count.

## 5. Exact two-piece cap at t=3

[ContractionTwoPiece.lean](Research/ContractionTwoPiece.lean) proves the
following exact feasibility statement for a natural-number cap R:

\[
\operatorname{TwoPieceFeasible}(R)
\quad\Longleftrightarrow\quad
2{,}825{,}912{,}320\le R.
\]

`TwoPieceFeasible` permits arbitrary finite indexing, arbitrary overlap,
and at most two listed slots. The optimal cap is

\[
R_0=220\left(\frac{448^3}{7}\right)=\frac{220}{7}\,448^3.
\]

The division is exact because `448^3` is divisible by 7.

### Lower bound

There are eight labels. At most two supports covering them force some support
to contain at least four labels, even if the supports overlap. At t=3 the grade
sizes are 1,3,3,1, so a homogeneous support contains at most three labels.
The large support is mixed. Substituting k>=4 into the all-size bound gives

```text
7P >= D * (7*4^2 + 36*3) = 220D.
```

This directly proves the lower bound for arbitrary covers; it does not depend
on the correctness of the earlier Python partition enumerator.

### Attaining cover

The low support contains the empty label and all three singleton labels.
The high support contains the three two-element labels and the full label.
They cover all eight labels. Their weight sums are respectively
`11264, 250880` and `250880, 11264`, giving product `2825912320` in both cases.
Closed Lean `decide` proofs check the two products using ordinary kernel
reduction. No `native_decide` is used.

The earlier universal bound at t=3,m=2 yielded only `R >= 16D`.
The exact value `(220/7)D` strengthens that lower bound by the factor
`55/28`, approximately 1.9643. This ratio is a stronger obstruction within
the support model, not an algorithmic speedup.

### Different objectives must remain distinct

| Construction at t=3 | Pieces | Uniform cap divided by D | Chosen total integer budget |
|---|---:|---:|---:|
| Low/high support cover | 2 | 220/7 | 12 = 6+6 |
| Cardinality layers | 4 | 9 | 8 = 1+3+3+1 |
| Singleton supports | 8 | 1 | 8 |

The two-piece uniform cap is optimal. The chosen budget 12 in its witness
is not asserted to be the least aggregate budget of every two-piece cover.
The global minimum aggregate budget is 8, and its least piece count is 4.

Only the two-piece entry of the earlier t=3 numerical frontier receives a new
independent Lean optimality theorem here. The other finite frontier entries
and the reported uniqueness of optimal partitions retain their existing
evidence status. The 720 observed mixed-bound equality cases do not become
a general equality classification by association.

## 6. Delivered modules

| File | Public theorem roots | Main contribution |
|---|---:|---|
| [ContractionMixedBound.lean](Research/ContractionMixedBound.lean) | 9 | All-size penalty and attaining family |
| [ContractionRigidity.lean](Research/ContractionRigidity.lean) | 16 | Optimal-budget structure and exact minimum piece count |
| [ContractionTwoPiece.lean](Research/ContractionTwoPiece.lean) | 12 | Exact t=3 two-piece cap and explicit cover |
| [ContractionIntegerGap.lean](Research/ContractionIntegerGap.lean) | 4 | Sharp additive-two gap and large-support additive-three gap |

These 41 are named public theorem roots, not 41 independent discoveries.
Master imports all four modules while retaining the existing foundation and
compression imports from the publication base.

## 7. Verification, interruption and exact-source recovery

The individual compilations used Lean **4.35.0**, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, with
`-j1 -DwarningAsError=true`. Their exit codes were all zero.

| Module | Observed compilation seconds | Public roots |
|---|---:|---:|
| MixedBound | 2.223 | 9 |
| Rigidity | 1.9196872329921462 | 16 |
| TwoPiece | 178.156 | 12 |
| IntegerGap | 268.205 | 4 |

These are local compilation durations, not mathematical performance benchmarks.
The individual axiom reports used only subsets of `propext`,
`Classical.choice`, and `Quot.sound`. The recovered sources contain no
`sorry`, `admit`, `native_decide`, custom axiom declaration, or unsafe proof.

The integration attempts ran on the contribution branch based on
`068bcf66c51a61dde1c68c625c7887d2f08c9751`:

| Attempted scope | Master outcome | Reached configured timeout? | Complete axiom audit |
|---|---|---|---|
| 139 modules, before IntegerGap | External termination, exit -9 after 325.761 seconds | No, limit 600 seconds | Not run |
| 140 modules / 2,217 intended roots, with all four modules | External termination, exit -9 after 155.479 seconds | No, limit 1,200 seconds | Not run |

Both Master logs were empty and neither attempt produced the expected Master
object. There was no Lean proof diagnostic in those logs, but the lack of a
diagnostic is not successful verification. The execution environment then
became unavailable. The numbers above describe the historical attempted
branch; they are not a census or successful audit of current main, which
also contains a separate compression extension.

The four complete source texts were recovered from recorded tool outputs.
A pure-JavaScript SHA-256 implementation, checked against standard test vectors,
matched each recovered UTF-8 source to the hash recorded after its successful
individual compilation. GitHub blob contents were fetched and independently
matched again before publication. This preserves the exact checked source
bytes; it is not a new compiler run.

Commit-pinned reads also established that the six existing local dependencies
(Cover, Construction, Budget, Boundary, Slack and Threshold) and all three
project configuration/pin files are byte-identical between the compiled base
and publication base `a042b28fcd2ce8420fd0fdf7667360137bb15dca`.
This confirms source compatibility of those dependencies, not a fresh build.

The complete original receipt JSON files and compiled objects could not be
recovered. The JSON accompanying this report is explicitly a transcription of
observed metadata, not a replacement masquerading as an original receipt.
The [IntegerGap compiler log](audit/rigidity/IntegerGap-original-success.log)
was recovered exactly and matched its recorded SHA-256. Receipt and object
hashes in the summary are retained identifiers; the corresponding original
files are not included.

The publication is a **draft contribution** until a fresh integrated build and
complete axiom audit succeed on its final commit.

## 8. Reproduction gate

Use the repository's pinned environment and existing master verifier:

```sh
cd lean
lake update
lake exe cache get
lake build Master
lake env python3 check_master.py --target Master --output /tmp/math-rigidity-audit
```

The final two commands have not completed successfully on this publication.
Do not present the previous 130-module or 136-module receipts as covering
these additions. Follow the verifier's dependency-pin and resume requirements
documented in [README.md](README.md). Record the actual final import closure,
all returned theorem names, source/object hashes, and complete axiom report.

The existing manual Lean audit workflow can build a chosen source ref, but
it was not dispatched during recovery. It does not by itself enforce the full
`check_master.py` theorem census and axiom policy.

## Paths forward

1. Complete the fresh integrated Master build and axiom audit on the published
   source. This is the remaining engineering verification gate.
2. Prove the full equality classification for the mixed-support bound. The
   attaining family and finite experiments suggest two adjacent grades with
   one singleton grade class; that necessity-and-sufficiency theorem is not
   included.
3. Extend exact cap-versus-piece-count results beyond t=3,m=2, using grade
   capacities, the all-size mixing penalty, and overlap removal.
4. Establish the intended matrix-rank identification with its exact support
   hypotheses, then provide a public-input evaluator with charged enumeration,
   weighting, padding, setup, verification, and bit-operation costs.
5. Only after those bridges, compare an actual uniform factoring algorithm
   with the efficiency contracts in better.lean. The present results settle
   support-model questions, not those algorithm-existence propositions.

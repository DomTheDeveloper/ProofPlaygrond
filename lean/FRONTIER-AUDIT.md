# RSA research frontier: bounds and evidence

By **Dom the Developer**. Audit date: **2 December 2026**.

No audited result demonstrates an end-to-end general-RSA improvement over the
applicable NFS benchmark. The strongest recorded general algorithm contribution
is a smaller-grid quantitative refinement of a named deterministic construction.
Local contraction improvements and bounded timing gains have separate scopes.

## Coverage

The conversation-history service was unavailable. This audit covers the supplied
conversation excerpts, surviving workspace projects, repository papers and claim
registers, retained timing data, and primary literature. It does not claim access
to every complete chat.

Current-main snapshot: `a5aa2234f4182f7b048cc9e2e693cef1c040ac68`,
[PR #321](https://github.com/DomTheDeveloper/math/pull/321).
Master project: [PR #316](https://github.com/DomTheDeveloper/math/pull/316),
head `acaabfd1409bcf90bf44e5a94f4832a50a609635` when inspected. The baseline inventory includes 483 preserved RSA
Lean sources and 80 TeX papers. Its historical integrated receipt records 123
compiled modules and 2,035 public theorem declarations. These are inventory and
baseline verification counts, not new discoveries or a claim that every paper
sentence is formalized.

## Best recorded general bound

The original algorithm, compiler, and deterministic subexponential theorem are
upstream work by Rudich and Rousseau. Our smaller-grid modification changes the
grouping grid from order K^8 to K^6. For input length b, it changes the quantified
envelope from `2^O(b/(log b)^gamma8)` to

    T(b) <= 2^(C (b+1)/(1+log(b+1))^gamma6),
    gamma8 = log(12/11)/log(16) = 0.03138272052...,
    gamma6 = log(12/11)/log(12) = 0.03501595402....

One fixed machine and C > 0 work for all b. The underlying machine type is
`TM2ComputableInTime encodeNat encodeNat Nat.minFac`. The bound includes the
compiler/simulation charges. A larger denominator power improves the envelope;
this does not prove an exact speed ratio. Its exponent b/(log b)^gamma6 remains
asymptotically much larger than both b^(3/4) and the NFS exponent
b^(1/3)(log b)^(2/3).

The historical receipt reports a successful 1,947-job build. A later isolated
replay was prepared but had not invoked Lean; this audit does not call it a
successful fresh check. The literal 2,048-bit terminal sum still contains
`2^90,192,961,866,240` indices.

Sources: [grid note](../problems/rsa/artifacts/factoring-exponents/grid-cost/original-notes.md),
[machine theorem](../problems/rsa/lean/projects/grid-cost/InputRate.lean),
[historical receipt](../problems/rsa/artifacts/factoring-exponents/grid-cost/verification.txt).

## Local contraction and the finite-cover gap

The ternary analysis lowers the leading local width coefficient from 11/12 to
`log2(1792)/12 = 0.900612910171...`, a 1.7513% decrease. Its leading-width sixth
threshold changes from 21 rounds to 18 on the stated schedule. Padding, weights,
choice enumeration, and compilation remain separate costs. This coefficient
and the smaller grid are not a combined certified machine-time improvement.

The prior `TernaryTradeoff.rankProduct` proves a one-support bound. The new
`Research/ContractionCover.lean` addresses the missing covering step: if m
supports cover all 2^t crossing labels and each has the stated dimension-product
cap R, then `1792^t <= m^2 R`. Overlap is allowed. Empty families cannot cover
even the t=0 label. The numerical dimension formula is distinguished from its
separate matrix-rank interpretation. This is not a general factoring lower bound.

For a support S consisting of subsets Q of Fin t, the exact numerical product is

    P_t(S) = (sum over Q in S of 8^t 7^|Q|)
             (sum over Q in S of 8^t 7^(t-|Q|)).

Each grade has product 448^t. Cauchy--Schwarz gives
`448^t |S|^2 <= P_t(S)`. A cover of 2^t labels by m supports contains one with
`2^t <= m |S|`; combining these inequalities gives the stated tradeoff.
Thus pieces cannot be made uniformly cheap in this model without paying in
their number. The proof uses integer inequalities throughout, including t=0.

Sources: [contraction note](../problems/rsa/artifacts/factoring-exponents/contraction/original-notes.md),
[formula register, display 34](../problems/rsa/lean/projects/factoring-exponents/formula-index.md).

## Sixth-root results retain their promises

Write N=pq with q<p. Classical bounded-divisor work has cost roughly sqrt(q),
with input-length and logarithmic factors, for least factor q. Thus
q <= N^(1/3) yields N^(1/6), while
balanced products give the fourth-root scale. A sufficiently small scaled factor
gap gives another sixth-root family. For a supplied correct ratio interval of
width 2^(-h), the charged bound is `O-tilde(N^(1/5) 2^(-3h/5))`.
It reaches the sixth-root point at h >= b/18 bits, requiring 114 correct ratio
bits at 2,048 bits. Producing the correct short list from arbitrary N remains
an additional obligation. The Lean ratio lemmas verify exponent arithmetic;
they are not a complete runtime proof for an executable recovery algorithm.

The fixed-minus-three local radius exponent is `m/(4m+2)`, whereas the
whole-search exponent is `(m+1)/(4m+2) = 1/4 + 1/(8m+4)`. At m=1 a local
sixth-root radius accompanies a full one-third search exponent; at m=2 the
whole-search exponent is 3/10. It tends to 1/4, not zero. Further sixth-root
reductions retain extra input-information assumptions. An
upstream machine beating every fixed N^(1/k) eventually is also not necessarily
polynomial in the input bits. No unrestricted practical N^(1/6) or NFS
improvement follows from these statements.

Sources: [exponent paper](../problems/rsa/papers/factoring-exponents/paper.md),
[Eisenstein arcs](../problems/rsa/papers/eisenstein-arcs/paper.md).

## PN recurrence and reverse graphs

The PN project proves the exact endpoint
`P_N^[floor(sqrt N)](0) = floor(sqrt N) + (p-q)` for N=pq, q<p. Literal iteration
uses floor(sqrt N) transitions. A short formula whose parameters include the
unknown factors does not compute this endpoint cheaply from N.

The master already contains the endpoint and transition-count results in
`Research/PnScaling.lean` and `Research/PnCosts.lean`. The separate PN project
records 306 declarations, including determinant-24 strip certificates and a
63/40 builder condition, with the complete schedule and bit-cost refinement
still open. Graph lifting laws and 4096/8192-bit supplied-operand arithmetic are
also distinct from N-only recovery of arbitrary factors at those sizes.

The recovered PN scaling archive has one synthetic instance at each of twelve
sizes. Literal N-only recovery succeeded at 16, 24, and 32 bits. Nine larger
instances exhausted their budgets; the 4096-bit row records 1,000,000 transitions
and no first answer. Factor-assisted roundtrip timings are separate controls.
This is a bounded single-run observation, not an impossibility theorem.
[Extracted evidence and source hash](audit/frontier/pn-archive-evidence.json),
[unchanged synthetic experiment record](audit/frontier/pn-scaling-source.json).

## Recomputed bounded benchmarks

The script rereads 4,342 archived cases and 212,758 durations. Every saved
case median agrees with the raw samples. This is an analysis of old data,
not a fresh timing experiment. The 32-bit cohort has 100 cases. Ratios below
are baseline median divided by candidate median.

| Candidate / baseline | Ratio | Candidate wins |
|---|---:|---:|
| Affine / old boxes without counters | 12.2986 | 100/100 |
| Affine / old boxes with instrumentation | 13.1394 | 100/100 |
| Affine / refined trial division | 0.469793 | 18/100 |
| Wheel / parity Fermat | 2.46512 | 99/100 |
| Wheel / refined trial division | 9.98701 | 80/100 |

Refined trial division beats affine on the group median. Per-case wheel/trial
ratios range from 0.0640 to 116.167; a best case is not blanket dominance.
There is no GNFS timing comparison. The affine code's stated bound is
O(2^(b/4)b^3 + 2^(b/2)b^2); the old boxes have O(2^(b/2)b^4). Both are exponential.
This experiment's largest recovery has 32 bits, not the maximum size of every
unrelated solver. The hybrid notes include one ordinary 120-bit case and
explicitly structured 2,048-bit cases, without a general speedup guarantee.

Evidence: [statistics](audit/frontier/benchmark-audit.json),
[script](audit/frontier/recompute_benchmarks.py),
[raw timing archive at the audited main commit](https://github.com/DomTheDeveloper/math/blob/a5aa2234f4182f7b048cc9e2e693cef1c040ac68/problems/rsa/artifacts/reverse-route-speed/benchmark/recovery-benchmark-raw.jsonl.gz),
[method scope](../problems/rsa/code/reverse-route-speed/README.md).

## Applicable external comparison targets

Standard GNFS uses heuristic L_N[1/3,(64/9)^(1/3)], constant 1.922999....
Coppersmith's multiple-number-field variant already gives theoretical heuristic
constant 1.901883.... A claim below 1.923 alone is not automatically below every
known theoretical variant. [Coppersmith, 1993](https://doi.org/10.1007/BF00198464).

The established Harvey-Hittmeir deterministic benchmark is
O(N^(1/5) log(N)^(16/5)/(log log N)^(3/5)); newer 2026 formalizations and
manuscripts mean it should not be called the unqualified latest bound.
[Primary paper](https://arxiv.org/abs/2105.11105).

The mutable KeyBreak URL now serves a 2 December 2026 manuscript claiming
expected L_N[1/3,1.943136523798923759] under Dirichlet GRH, superseding its earlier
2.97 claim. This is external, unrefereed work not independently certified by
this audit, and its constant is above 1.901883. [Current manuscript](https://crypto.sjtu.edu.cn/factoring.pdf).

Cogentic's November manuscripts claim deterministic exp(3(log N)^(3/4)) and
unconditional randomized L_N[1/3,105]. Their READMEs say full Lean formalizations
will be released; that statement is not a build receipt checked here.
[Deterministic](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/deterministic_factoring_l34),
[randomized](https://github.com/google-research/google-research/tree/master/cogentic_research_papers/integer_factorization).

## Precomputation and local arithmetic

One-query cost must include build, setup, online work, and verification. Reusing
an index across Q inputs changes the accounting only when correctness permits
that reuse. Record both first-answer cost and amortized cost, plus index size
and peak space. The 2026 Fan Factories working paper gives a relevant heuristic
comparison: about 1.793 online after a roughly 1.923 precomputation budget in
L[1/3] constants. Its Lean checks certify finite algebra, not NFS heuristics.
[Primary paper](https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf).

The residue and character atlas proves useful compatibility and counting
identities. A short description of a large surviving set is not a cheap selector
for its productive member. Likewise, the batched-evaluation record reports a
24.47-fold local algebra gain and 0/10 recoveries in its bounded 1024-bit trials.
Neither finite failure proves impossibility nor local speedup proves a complete
factoring improvement. [Recorded scope](../problems/rsa/papers/batched-evaluation/paper.tex).

## A direct polynomial-to-real-L bridge

`Research/PolynomialLBridge.lean` preserves a fixed machine and its actual
execution traces. Taylor's inequality, with y=c*(log N)^(1/3), gives

    (log N)^k <= (3k)! / c^(3k) * exp(c*(log N)^(1/3)).

For sufficiently large N, the log-log factor in L[1/3,c] is at least one.
Canonical binary length also satisfies b+1 <= (3/log 2)*log N for b>=2.
Combining these yields an explicit constant multiplying L for any polynomial
trace bound `T(b) <= C (b+1)^k`:

    A = C (3/log 2)^k (3k)! / c^(3k),
    steps <= A exp(c (log N)^(1/3) (log log N)^(2/3)).

The multiplier may depend on c; the machine and its actual traces do not.
Thus polynomial factoring, if it exists, implies every positive
literal L[1/3,c] target using the same machine. This removes the extra general
analytic-bridge premise from the polynomial/linear consequences in better.lean.
It does not prove that a polynomial factoring machine exists. The sharp general
discrete/real equivalence remains a separate obligation.

## Paths forward

1. Replay the patched grid theorem with all affected engine modules rebuilt.
   A historical successful log and a prepared replay are different evidence.
2. Connect the ternary contraction to an actual evaluator: prove padding,
   complete coverage, weights, choice enumeration, and compilation costs before
   combining its coefficient with the smaller grid. The finite-cover bound
   prevents treating arbitrarily many pieces as free.
3. Seek a public-input construction that produces and cheaply enumerates a
   guaranteed sufficiently small candidate family. A compatibility test or a
   compressed description alone does not meet this obligation.
4. Use exhaustive small instances and held-out toy cohorts to test assumptions,
   with independent output verification and every phase charged. Compare with
   the strongest relevant bounded method, not only an older local prototype.
5. Keep positive and negative claims symmetric: a new general speedup needs a
   correct algorithm and a proved cost; a general impossibility needs a theorem
   covering every relevant machine. Neither follows from finite observations.

The historical graph-complexity document's universal combination and information
claims were withdrawn and its midpoint residue condition corrected. This is a
repair of overstatements, not a proof that compression or shared work cannot help.

## Verification of this contribution

The targeted verifier checks baseline source/object hashes before reuse, compiles
the changed targets, audits current theorem axioms, and records exact commands
and hashes. The completed run passed with Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and the project's pinned mathlib.
It covers 125 modules and exactly 2,050 public theorem roots, 15 more than the
master baseline. These include helper lemmas, not 15 independent discoveries.

Both new modules were compiled successfully and their original source, object,
compiler, command, and log evidence revalidated. The changed `better` and
`Master` entry points also compiled successfully. The final run freshly audited
all 2,050 roots, with exact returned-name coverage and only `propext`,
`Classical.choice`, and `Quot.sound`. The source scan found no `sorry`, added
axiom, unsafe implementation, or native proof shortcut in the checked closure.

The 121 unchanged baseline modules were reused after source/object/dependency
hash validation. External package caches were reused, not independently rebuilt.
The polynomial module used `-j1` and had no warning or error diagnostics; the
cover and integration commands also used `-DwarningAsError=true`.

The first Master integration attempt encountered a namespace lookup problem.
The verifier repaired the import view without changing proof sources and reused
the already successful `better` object only after exact input and output hash
checks. That attempt is retained separately; the final receipt reports success.

Consult [verification.json](audit/frontier/verification.json) for the complete
receipt, [builder evidence](audit/frontier/builders/copies.json) for the original
module checks, and [verify_frontier.py](audit/frontier/verify_frontier.py) for the
procedure. Baseline reuse is not described as a fresh rebuild.

## Subsequent constructive extension

The [contraction boundary study](CONTRACTION-BOUNDARY.md) advances the support
model beyond this first audit: executable covers attain its universal bound,
the exact grade-mixing penalty is proved, overlaps are constructively removed,
and the aggregate integer-budget optimum is attained. Its five new modules,
bounded exhaustive experiment, closed Lean examples, and separate verification
receipt preserve the distinction between support dimensions and machine time.

# Bounded execution, complete accounting, and clocked factoring questions

By **Dom the Developer**.

## Verification status

**This is a draft integration.** Three new modules passed their separate checks
with pinned Lean 4.35.0 and warnings treated as errors. They contain **34 named
mathematical declarations and 10 named regression proofs**. Their reported
axiom dependencies were confined to `propext`, `Classical.choice`, and
`Quot.sound`.

| Source | New public declarations | Status |
| --- | ---: | --- |
| [RSAMap/BoundedExecution.lean](RSAMap/BoundedExecution.lean) | 15 | Separate compilation and printed axiom reports passed. |
| [Research/PolynomialAccounting.lean](Research/PolynomialAccounting.lean) | 19 | Separate compilation and printed axiom reports passed. |
| [Research/BoundedExecutionTests.lean](Research/BoundedExecutionTests.lean) | 10 | Separate compilation and exact test-theorem axiom coverage passed. |
| [Research/ClockedFrontier.lean](Research/ClockedFrontier.lean) | 12 | Draft; final compilation did not complete. |
| [Research/ExactInputLengths.lean](Research/ExactInputLengths.lean) | 23 | Draft; compilation did not complete. |
| New wrappers in [better.lean](better.lean) | 5 | Draft; integration check did not run. |

These **84 declarations include helper lemmas, wrappers and regression proofs**;
they are not 84 independent discoveries. Only the first **44** are included in
the confirmed new checked count.

The compiler repeatedly terminated with signal 9, and the execution environment
then became unavailable. A reserved-word parsing error in the clock module was
fixed before its final interrupted attempt. No successful compilation is claimed
for the corrected clock source, the exact-input-length source, the modified
entrypoints, or the complete combined import graph.

The source inventory for the intended combined check was 147 modules and 2,360
named public theorem declarations. **That combined axiom audit did not run.**
The [verification record](audit/clocked-frontier/verification.json) records
partial results and the remaining gates; it is not a successful integration
certificate. Recovered source bytes were matched against their recorded
SHA-256 hashes before preservation.

No general polynomial-time or quasipolynomial-time factoring algorithm has
been constructed by this extension. The existence questions below remain open.

## Checked result 1: an executable bounded simulator

`runFor M fuel start` executes the existing finite-control bit machine.
Its successful result contains the **actual transition count** and final
configuration. The checked central equivalence is:

```lean
runFor M fuel start = some (steps, finish) ↔
  steps ≤ fuel ∧ Runs M steps start finish ∧ Halted M finish
```

The budget counts successful transitions. Inspecting whether the final
configuration is halted is uncharged, consistently with the existing model.
Zero fuel therefore accepts an already halted configuration and rejects one
that still requires a transition. Extra fuel preserves the same final state and
the same actual halting time.

Timeout means that no halting trace fits the supplied budget. It does not prove
nontermination under larger budgets. The module separately proves soundness,
completeness, uniqueness of successful results, monotonicity in fuel, and the
exact success/timeout boundary when a halting trace is known.

`FactorsInFuel` adds the existing mathematical ordered-factor specification.
It is a proposition about the output, not a new primality oracle or an assertion
that checking output is free. The Lean interpreter's host runtime is also
separate from the simulated machine's transition count.

The checked regression module covers immediate halt, an endless loop, too little
fuel, exact fuel, and larger budgets. A two-transition example emits the fixed
pair `(3, 2)`. The tests prove that it factors 6 and fails to factor 15 for every
fuel budget. This is a test of the execution and output specification.

## Checked result 2: full phase and amortization accounting

The cost module proves closure and domination rules for the existing
`PolynomialTime` predicate, always measured in binary input length.

For four nonnegative phase envelopes, the checked theorem says:

```text
PolynomialTime(build + setup + online + verify)
  ↔
PolynomialTime(build) ∧ PolynomialTime(setup)
  ∧ PolynomialTime(online) ∧ PolynomialTime(verify)
```

This is a statement about the supplied envelopes. It does not identify a loose
upper bound with a program's tight running time.

For an amortized ledger with build cost B, query times t_i and per-query budget A,

```text
B(n) + sum_i t_i(n) ≤ queryCount(n) * A(n),
```

polynomial query count and polynomial A imply polynomial complete batch work
and polynomial B. Conversely, a nonpolynomial B together with polynomial A
forces a nonpolynomial query count under that exact ledger.

The count hypothesis matters. A checked numerical example uses build cost
`2^n`, exactly `2^n` unit-cost queries, and amortized budget 2. The ledger holds
despite the exponential build.

The machine-connected results additionally require actual contiguous
`PhasedFactorExecution` or `RunBatch` traces. Giving small numbers to phase names
does not supply those traces or prove a factorer exists. The storage theorem
also carries forward the model's prefix bound `input.length + 5 * time`.

## Draft result 3: remove finite exceptions from polynomial clocks

The clock module contains a proposed proof that an eventual polynomial bound on
a supplied natural-valued function can be made global without changing degree.
If `T(n) ≤ C*(n+1)^k` for all `n ≥ n0`, take

```text
C' = C + max({T(0), ..., T(n0-1)} ∪ {0}).
```

Then the desired global bound is `T(n) ≤ C'*(n+1)^k`. This finite maximum does
not provide an efficient method for finding a machine's unknown running-time
function.

The resulting proposed equivalence is:

```lean
PolynomialClockedFactoring ↔ PolynomialConjecture
```

It preserves the same fixed machine. Both sides remain open existence claims.
The file also proposes that a universal explicit-output polynomial clock cannot
have degree zero. **These twelve new declarations still need a completed Lean
check.**

The master header now clarifies the original ambiguity: the existing
polynomial-to-real-L theorem is conditional on a polynomial-time factorer. It
does not prove that such a machine exists.

## Draft result 4: every admitted length and the stronger output floor

The exact-input-length module uses Bertrand's theorem to propose a distinct-prime
semiprime `2*p` of exactly n bits for every `n ≥ 3`, and the classification

```lean
NonemptySize n ↔ 3 ≤ n
```

For those witnesses, the larger prime needs n-1 output bits. The machine can emit
at most one bit per transition on that output stream. The proposed uniform
worst-case consequence is therefore `T(n) ≥ n-1` at every `n ≥ 3`.

The proposed corollaries apply the bound to the exact worst-time function,
identify its positive and zero lengths, and show attainment at every admitted
length. **All 23 declarations in this module remain pending kernel verification.**

This argument concerns the declared domain, which includes easy even
semiprimes. It does not establish a superlinear lower bound, a bound of n-1 on
every individual balanced RSA input, or impossibility of linear-time factoring.
Its force comes from the explicit-output convention.

## Open conjectures

The definitions fix the machine and all constants before quantifying over
inputs. Each input contains only public N.

| Draft master proposition | Required witness | Status |
| --- | --- | --- |
| `ClockedPolynomialFactoring` | A fixed factorer succeeds under `C*(n+1)^k` on every admitted input. | Open; intended executable reformulation of the existing polynomial question. |
| `ClockedQuasipolynomialFactoring` | A fixed factorer succeeds under `C*(n+1)^(k*(bitLength(n+1)+1)^j)`, with all parameters fixed. | Open; polynomial clocks are the level-zero case. |
| `LinearSpacePolynomialFactoring` | A polynomial-clocked factorer uses at most `S*(n+1)` total stored bits at every reachable prefix within the clock. | Open; adds a storage requirement to polynomial time. |

The draft implication proofs connect these questions but do not assert strict
separation. These are propositions to investigate, not additional axioms.
Creating their definitions does not solve them.

## Remaining verification gates

The project pins Lean 4.35.0 and mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

In a prepared environment with the pinned dependencies, the existing checker
can reproduce the successful leaf checks and finish the drafts:

```sh
cd lean
lake env python3 check_master.py --target Research.BoundedExecutionTests --output /tmp/clocked-bounded-audit
lake env python3 check_master.py --target Research.PolynomialAccounting --output /tmp/clocked-accounting-audit
lake env python3 check_master.py --target Research.ClockedFrontier --output /tmp/clocked-clocks-audit
lake env python3 check_master.py --target Research.ExactInputLengths --output /tmp/clocked-lengths-audit
```

A [prepared audit source](audit/clocked-frontier/NewDeclarationsAxiomAudit.lean)
prints the axioms of all 84 new declarations. It has not been executed.

After both draft modules pass, compile the modified entrypoints and run the
combined named-theorem axiom audit before promoting the integration. Reject
`sorryAx`, custom assumptions and compiler-trust shortcuts. The earlier
historical objects were hash-checked for planned reuse; a fresh rebuild of every
historical source was not completed or claimed.

## Paths forward

1. Finish the two pending module checks, then the changed entrypoints and combined
   axiom audit.
2. Supply a concrete finite-control factoring program with an actual correctness
   proof, beginning with a restricted family.
3. Derive build, setup, online and verification costs from that program's traces,
   retaining query-count and reuse assumptions for amortized claims.
4. Complete the quasipolynomial-to-real-L comparison as a separate rate theorem;
   it still would not construct an efficient algorithm.
5. For graph-compression claims, bound a finite cover of actual reachable machine
   configurations, including the work needed to discover a successful path.

The major unresolved requirement remains a fixed efficient factor-producing
machine from public N alone, together with complete correctness and cost proofs.

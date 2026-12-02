[Mathematics work](../../../../README.md) / [RSA and integer factorization](../../README.md) / [Main papers](../README.md)

# Exact Small Circuits and Lower Bounds for Reversible Prime Multiplication

By **Dom the Developer** · December 2, 2026

[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Written proofs](PROOFS.md) · [Gate schedules](circuits.json) · [Exhaustive results](exhaustive-results.json) · [Witness verification](circuit-verification.json) · [Lean correctness proof](lean/SmallWidthCircuits.lean) · [Parent paper](../../papers/reversible-prime-graphs/paper.pdf)

## Results

Let `L_NCT(n)` be the smallest sequential gate count for the model below.

| Operand slot width | Data wires | Promised prime pairs | Proven result |
| ---: | ---: | ---: | --- |
| 2 | 4 | 1 | **Exactly 1 gate** |
| 3 | 6 | 6 | **Exactly 8 gates** |
| 4 | 8 | 15 | **11 <= L_NCT(4) <= 40**; the exact optimum is unresolved here |
| Every n >= 3 | 2n | binomial(pi(2^n), 2) | **L_NCT(n) >= 2n**, by a written all-width argument |

The two-bit result is elementary. The three-bit optimum combines an explicit
8-gate circuit with a complete exclusion of every circuit of at most 7 gates.
The four-bit lower bound similarly excludes every circuit of at most 10 gates;
a separately constructed 40-gate witness supplies its upper bound.

These are finite circuit results. They do not establish an all-width polynomial
family, a polynomial synthesis algorithm, or a competitive factoring runtime.

## Exact optimization model

- Inputs: all prime pairs `2 <= q < p < 2^n`, including prime 2 and leading-zero
  padding in the two `n`-bit operand slots.
- Packed input: `E_n(p,q) = 2^n*p + q`; required output: `p*q` on `2n` bits.
- Gates: positive-control NOT, CNOT, and Toffoli; at most two distinct controls,
  with the target excluded from the controls.
- Cost: one unit per gate in a sequential, fixed external schedule.
- Wires: exactly `2n`; no ancillary or additional data wires.
- Unspecified inputs: free to map anywhere consistent with the gate circuit.
- Numbering: bit 0 is least significant.

This minimizes over all permissible completions of the promised mappings, not
only the chain completion in the parent paper. Every allowed gate is globally
reversible. Reversing the gate order recovers the packed factors with the same
gate count. Circuit storage and the controller are additional resources.

Changing the basis, adding negative controls or ancillary wires, or minimizing
parallel depth instead of gate count defines a different optimization problem.
The old five-gate two-bit example used ascending pairs including squares; it
does not apply to this promise.

## An optimal three-bit circuit

The following schedule is checked in the Lean companion. Each assignment uses
the current values, after all preceding assignments. `XOR` is exclusive-or.

| Step | Assignment | Gate |
| ---: | --- | --- |
| 1 | b3 <- b3 XOR (b1 AND b5) | Toffoli |
| 2 | b2 <- b2 XOR (b1 AND b4) | Toffoli |
| 3 | b5 <- b5 XOR 1 | NOT |
| 4 | b1 <- b1 XOR (b0 AND b4) | Toffoli |
| 5 | b5 <- b5 XOR (b3 AND b4) | Toffoli |
| 6 | b3 <- b3 XOR b1 | CNOT |
| 7 | b4 <- b4 XOR (b1 AND b2) | Toffoli |
| 8 | b2 <- b2 XOR (b0 AND b1) | Toffoli |

| p | q | Packed input | Product |
| ---: | ---: | ---: | ---: |
| 3 | 2 | 26 | 6 |
| 5 | 2 | 42 | 10 |
| 5 | 3 | 43 | 15 |
| 7 | 2 | 58 | 14 |
| 7 | 3 | 59 | 21 |
| 7 | 5 | 61 | 35 |

An independent solver found another 8-gate witness using five Toffoli gates and
three CNOT gates. Both are included in `circuits.json`; no secondary claim of
minimum Toffoli count is made.

## Why the finite optimality claims are proved

`exhaustive_nct.cpp` represents all promised executions exactly as bit columns.
It enumerates every permitted NCT gate. Its remaining-gate lower bound is the
number of columns that still differ from the desired output: one gate changes
only one column. It also skips gates that fix every promised row and caches
only completely explored failures. `PROOFS.md` proves that these pruning rules
preserve completeness. Bit zero remains available as temporary workspace;
the search does not forbid targeting it.

| Exclusion | Expanded search calls | Candidate gate transitions |
| --- | ---: | ---: |
| n=3, every schedule of length <=7 | 2,826 | 271,296 |
| n=4, every schedule of length <=10 | 1,823,157 | 422,972,424 |

The width-four search uses exact 120-bit keys in a 128-bit integer. The hash
map compares full keys, so hash collisions cannot conflate states. An
independent audit and replay reproduce the counts. The receipts record source
hashes, compiler, and timings. The proof is computational exhaustion with a
written correctness argument; it is not a Lean formalization of the search.

Two distinct SMT encodings cross-check the three-bit result. Their construction
and replay files are included. A solver timeout is recorded as UNKNOWN and
supplies no exclusion. Large unverified Z3 proof dumps are not part of the
certificate; the exhaustive C++ check has no solver dependency.

## What Lean checks

The Std-only Lean 4.35.0 companion checks the chosen circuit's gate validity,
all six promised forward and backward values, both inverse compositions on all
64 words, the two-bit one-gate values and zero-gate failure, and the finite
column-mask arithmetic used in the all-width argument. The audit covers 14
theorem declarations with no admitted proofs or extra axioms.

The exhaustive optimality lower bound and the full Bertrand-based argument
are outside this Lean file's scope. See the separate
[formal receipt](lean/SmallWidthCircuits.verification.json).

## Structure that survives every width

The written proof establishes two statements for n>=3:

1. Exactly positions 1 through 2n-1 change on at least one promised input.
   Bertrand's postulate supplies prime witnesses for the higher positions.
   Thus any one-target gate implementation needs at least 2n-1 gates.
2. Positive-control gates cannot achieve that bound. On a fixed six-pair subset,
   the unique update of bit two would require flip mask 61. When every active
   bit is updated only once, the only available control column covering that
   mask is the all-ones column 63; its positive conjunction cannot produce 61.
   Hence **at least 2n gates** are needed.

This is a linear lower bound, compatible with polynomial constructions. It is
not a lower bound excluding polynomial-time factoring.

## The width-extension experiment

A circuit at width n can retain all its old-pair mappings at width n+1 by
lifting the p-field wires and closing the output gap with n SWAPs. Three CNOTs
implement each SWAP, so this inheritance costs 3n extra NCT gates.

At n=3 this gives a 17-gate circuit on eight wires. It correctly handles all six
old pairs but fails all nine newly admitted pairs. For example, (11,2) is packed
as 178: the lifted circuit returns 134, while the required product is 22.
The full [counterexample record](width-lift-counterexample.json) is included.

This identifies the missing recurrence term: a correction that handles every
new pair while preserving all inherited mappings. Merely repeating an optimal
small circuit does not provide that correction.

The separate 48-gate width-four construction fixes promised outputs one row at
a time. Every used conditional macro is checked on all 256 words and expanded
into ordinary NCT gates using existing borrowed wires restored afterward.
It uses 9 NOT, 16 CNOT, and 23 Toffoli gates. Its finite search is a constructive
upper bound; it is not an optimality result or an efficient all-width procedure.

### A successful correction at width four

The separate [seeded extension](seeded-extension.json) improves the upper bound
to **40 gates**. It applies the three packing SWAPs before the canonical
three-bit circuit (equivalently, lift the circuit and close the output gap).
The 17-gate seed is followed by a **23-gate correction**. The correction fixes
all six old product states and handles all nine new pairs. Every macro and the
complete circuit pass full 256-state checks. The search tried 24 fixed-seed
orders and records setup and total experiment costs.

Thus a concrete 3-to-4 extension works. The 23-gate correction is specific to
this finite case; no bound on analogous corrections at arbitrary widths follows.

## What would establish polynomial time

Let G(n) be the gate count of a uniformly constructed family. The useful target
is a proved rule of the form

`G(n+1) <= G(n) + 3n + C(n)`,

where C(n) bounds the cost of correcting all newly admitted pairs. If
`C(n)=O(n^k)`, summation gives `G(n)=O(n^max(2,k+1))`. The correction circuit
must also be generated in polynomial time; polynomial size alone gives only a
nonuniform circuit family. Gate addressing and description storage must be
included in that analysis.

No such polynomial correction bound is proved here. Exact finite optima are
useful tests for proposed constructions, but fitting a polynomial to a few
values cannot prove an all-width recurrence. A useful all-width family does
not have to be optimal at every small width.

## Reproduce

The main checks need Python 3 and a GCC-compatible C++17 compiler with 128-bit
integer support. They do not require a SAT/SMT solver.

```sh
python3 run_checks.py
```

This compiles the exhaustive checker, reproduces the n=2 and n=3 optima and
n=4 lower bound, then simulates every stored witness on its complete word space.
The updated `exhaustive-results.json` and `circuit-verification.json` separate
source hashes, exact counts, compilation, search, and full-process timings.

To reproduce the constructive four-bit searches:

```sh
python3 construct_n4.py
python3 seeded_extension.py
```

The unseeded constructor tries at most 100 fixed-seed orderings with a
35-second search cutoff checked between trials. The seeded extension tries
at most 24 orderings with a 10-second cutoff checked between trials.
Setup and witness-verification costs are identified in the receipts.
The time a selected candidate was first found differs from the cost of
finishing all trials. Timings are toy synthesis and verification measurements,
not a factoring benchmark. A slower host can reach the cutoff after fewer
trials; the frozen gate schedules can be checked independently of the search
rerun.

Optional solver cross-checks require the Python Z3 bindings (version 5.4.1 was
used here):

```sh
python3 synthesize_columns.py --n 3 --depths 5,6,7,8 --timeout-ms 15000 --output n3_results.json
python3 row-model/replay_smt.py row-model/n3/depth-07.smt2 --timeout-ms 20000
```

The Lean companion requires the pinned Lean 4.35.0 compiler and Std only:

```sh
python3 lean/verify.py --lean /path/to/lean-4.35.0
```

## Sources and attribution

The partial-specification exact-synthesis approach is established literature:
[Große, Chen, Dueck and Drechsler, GLSVLSI 2007](https://agra.informatik.uni-bremen.de/doc/konf/07glsvlsi_exact-sat-toffoli.pdf).
Their generalized-Toffoli basis is broader than the at-most-two-control NCT
basis used here. This study does not claim priority for exact synthesis.

Bertrand's postulate is used in the written all-width lower bound. A primary
formal implementation is documented in
[Mathlib.NumberTheory.Bertrand](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html#Nat.exists_prime_lt_and_le_two_mul).
The present Lean companion does not import that proof or formalize the whole
all-width deduction.

Prepared with AI assistance. Public byline: Dom the Developer.

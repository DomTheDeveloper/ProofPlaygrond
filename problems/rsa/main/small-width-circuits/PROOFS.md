# Exact small circuits and an all-width lower bound

By Dom the Developer

## Model and scope

At width `n`, the promised inputs are `E_n(p,q) = 2^n*p+q`, where `p > q`
are primes below `2^n`. The required output is the numerical product `p*q`,
padded to `2n` bits. The gate basis is ordinary positive-control NOT, CNOT,
and Toffoli. Each gate has one target and zero, one, or two distinct controls;
the target is not a control. Every gate has unit cost. There are no added
data wires, and the gate schedule is fixed external control.

All claims below use that exact promise and gate basis unless stated otherwise.
In particular, the unrestricted word-transposition metric in the final section
is a different metric. None of the results establishes an efficient all-width
inverse or an asymptotic improvement in factorization.

## 1. Every nonzero bit is an active target at every width n >= 3

Call a position active if at least one promised input has a different bit in
its required output. A gate can change only its target, so every active
position must be targeted at least once.

**Theorem.** For every `n >= 3`, the active positions are exactly
`{1,2,...,2n-1}`. Therefore every one-target-bit gate circuit needs at least
`2n-1` gates, regardless of the allowed control functions.

**Proof.** Since `p > q` are primes, `p` is odd. Thus the least significant
product bit is `p_0*q_0 = q_0`, equal to the packed input bit; position zero is
never active. The other positions have explicit witnesses:

| Position | Witness | Why the bit changes |
|---|---|---|
| `j=1` | `(p,q)=(7,3)` | `q_1=1`, whereas `(21)_1=0`. |
| `2 <= j <= n-1` | `q=2`, prime `2^(j-1) < p < 2^j` | The packed low-field bit is zero and `(2p)_j=1`. |
| `j=n` | `(p,q)=(3,2)` | The input bit is the low bit of `p`, equal to one, while `6 < 2^n`. |
| `j=n+t`, `1 <= t <= n-1` | `q=2`, prime `2^t < p < 2^(t+1)` | The packed bit is `p_t=1`, whereas `2p < 2^(n+1) <= 2^j`. |

The primes in the two interval rows exist by Bertrand's postulate. Its common
form `m < p <= 2m` gives the strict upper inequality here because `m` is a
power of two at least two, so `2m` is composite. All witnesses satisfy `p<2^n`
and `p>q`. This proves the claim.

The invoked classical theorem has a primary formal proof in mathlib:
[`Nat.exists_prime_lt_and_le_two_mul`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html#Nat.exists_prime_lt_and_le_two_mul).
The active-target deduction above is given here as a mathematical proof; it has
not been imported into the accompanying Std-only Lean file.

## 2. Stronger all-width bound: positive-control NCT needs at least 2n gates

The active-target count cannot be attained for any `n >= 3`.

Use the same six small prime pairs at every such width, ordered as

`(3,2), (5,2), (7,2), (5,3), (7,3), (7,5)`.

Represent one column of six bits as an integer whose bit `r` is the value on
row `r`. The low-bit columns of the operands and products are:

| Quantity | Bit 0 | Bit 1 | Bit 2 | Bit 3 | Bit 4 | Bit 5 |
|---|---:|---:|---:|---:|---:|---:|
| `q` | 56 | 31 | 32 | 0 | 0 | 0 |
| `p` | 63 | 53 | 62 | 0 | 0 | 0 |
| `pq` | 56 | 47 | 29 | 14 | 16 | 32 |

All omitted higher columns are zero. The `p` columns occur at packed positions
`n,n+1,n+2`; the `q` columns occur at positions `0,1,2`.

Suppose a circuit used at most `2n-1` gates. The first theorem forces exactly
one gate targeting each nonzero position, and none targeting position zero.
At the unique update of position two, every other column is therefore either
its original column or its final column. Position two needs flip column

`32 XOR 29 = 61`.

The only original or final column that contains all the one-bits of `61` is
the all-ones column `63` (the initial low bit of `p`). A positive conjunction
can equal `61` only if each control column contains every one-bit of `61`.
Consequently every usable control would have to be all ones. Their conjunction
is `63`, as is the unconditional NOT mask, never `61`. Contradiction.

**Therefore `L_NCT(n) >= 2n` for every `n >= 3`.** This proof actually allows
arbitrarily many positive controls per one-target gate. It does not cover
negative controls or arbitrary Boolean control functions.

This is a linear lower bound, entirely compatible with a polynomial-size
family. It supplies a precise constraint for synthesis, not a general
factorization barrier. For `n=3` it independently proves that five gates are
impossible. For `n=4` it independently proves that seven gates are impossible.

## 3. The exact width-two result and the width-three optimum

At width two the only descending distinct prime pair is `(3,2)`. Its packed
input is `14 = 1110_2`, and its product is `6 = 0110_2`. One NOT gate targeting
position three works. Zero gates cannot change the word, so the optimum is
exactly one.

At width three there are six promised pairs. Exhaustive search over all
positive-control NCT schedules of length at most seven finds none; a schedule
of length eight exists. An explicit eight-gate schedule supplied by the
independent constraint search is:

| Step | Target | Positive controls |
|---:|---:|---|
| 1 | 3 | 1, 5 |
| 2 | 2 | 1, 4 |
| 3 | 5 | none |
| 4 | 1 | 0, 4 |
| 5 | 5 | 3, 4 |
| 6 | 3 | 1 |
| 7 | 4 | 1, 2 |
| 8 | 2 | 0, 1 |

The independent C++ exhaustive replay in this directory also finds an
eight-gate schedule, and proves that no schedule of at most seven gates meets
the promise. Its result is computationally exhaustive for this finite model.
It is not a Lean kernel proof of optimality. The all-width existence theorem
and finite circuit correctness have separate scopes of formal verification.
`SmallWidthCircuits.lean` independently kernel-checks the displayed eight-gate
schedule, all six forward/backward promised values, and both inverse
compositions on every one of the 64 words. Its 14-theorem audit passes under
Lean 4.35.0 with Std only and no admitted proofs or additional axioms. It also
checks the finite mask arithmetic used in the proof in Section 2; the complete
all-width circuit lower-bound argument remains the written proof above.

At width four, the independently audited exhaustive search returns UNSAT for
every schedule of at most ten gates, proving the finite-model lower bound
`L_NCT(4) >= 11`. This does not establish an exact width-four optimum.

A separately verified finite extension supplies the upper bound
`L_NCT(4) <= 40`: a 17-gate lifted width-three seed followed by a 23-gate
correction satisfies all 15 width-four prime-pair mappings while preserving
the six inherited product mappings. Thus the current verified interval is
`11 <= L_NCT(4) <= 40`. This is one finite extension, not a proved all-width
circuit recurrence or polynomial-size family.

## 4. Why the bit-parallel exhaustive search is complete

Let there be `m` promised rows and `w=2n` wires. A state is the tuple
`C=(c_0,...,c_(w-1))`, where `c_j` is an `m`-bit integer recording wire `j`
across the promised rows. This is an exact transposition of the usual table
of `m` current words, with no information lost about any promised execution.

A gate with target `t` and control set `A` applies

`c_t <- c_t XOR (AND over a in A of c_a)`.

The empty conjunction is the all-ones `m`-bit mask. All other columns remain
unchanged. This is exactly the simultaneous action of NOT, CNOT, or Toffoli
on the promised words. The exhaustive search enumerates each target, every
zero-control gate, each single non-target control, and each pair of distinct
non-target controls. There are

`w * (1 + (w-1) + choose(w-1,2))`

gates: 28 for four wires, 96 for six wires, and 232 for eight wires.

The search need not enumerate unpromised input words. Every allowed gate is
a permutation of the entire word space, so every candidate schedule is already
globally reversible. Only the six requested mappings constrain the endpoint.
If two prefixes have the same state on all promised rows, all future gates act
identically on those rows; their different behavior on unpromised inputs is
irrelevant to this specification.

### Sound pruning

Let `F` be the target tuple and `h(C)` count columns with `c_j != F_j`.
Each such column must be targeted at least once in every completion. One gate
changes one column, so `h(C)` is an admissible lower bound on remaining gates.
The search rejects a node only when `h(C)` exceeds its remaining budget.
It updates this count exactly after each candidate gate.

A gate with an all-zero flip mask leaves every promised row unchanged and can
be deleted from any successful schedule. Skipping it is sound for an
at-most-budget search. The code accepts the goal at any depth, rather than
requiring an exact number of gates; this distinction makes its budget-cache
rule valid.

A cached state is entered only after all its possible continuations within a
given remaining budget have failed. Failure at budget `B` implies failure at
every smaller budget, so a later visit with budget at most `B` can be pruned.
The state, not the prefix schedule, determines all future promised behavior.

### Audit of the concrete C++ implementation

The independently replayed source has SHA-256

`bde646c4ec3c035815e1ae24fe97c82d1841e3d5df72bb87d1885376564d24f2`.

The finalized program restricts widths to two, three, and four, so its packed
state uses respectively four, 36, and 120 bits, safely within `__uint128_t`.
At width four each column contains 15 rows, the highest shifted bit is 119,
and the 15-bit mask is well within the underlying integer type. The control
mask uses eight bits at most and never includes the target; its population
count is at most two. Target XORs cannot spill into adjacent columns.

The custom hash combines the low and high 64-bit halves only to select a hash
bucket. `std::unordered_map<__uint128_t,unsigned,Hash>` retains the full
128-bit state as its key and uses full-key equality to resolve collisions.
Consequently two unequal states with the same hash are not merged or pruned.
Unsigned arithmetic in the hash may wrap, which is defined behavior and does
not change that equality check.

The initial mismatch count and its updates agree with the definition above.
The early goal and bound checks make subtraction of one from the remaining
budget safe: a non-goal with budget zero returns before the transition loop.
The failure cache is populated only after all candidate transitions fail.

The independent replay returned UNSAT at width three and budget seven with
8,190 recursive calls, 2,826 expanded calls, and 271,296 candidate transitions.
The same audited program returns SAT at budget eight. The finalized 128-bit
version was independently replayed again at width three and budget seven and
at width four and budget ten. The width-four result is UNSAT, with 4,617,141
recursive calls, 1,823,157 expanded calls, and 422,972,424 candidate transitions.
There are 1,809,379 cached failed states. These counts reproduce the original
runs; elapsed timings are machine-specific. The finalized source copy is
`exhaustive_nct.cpp`, and its independent replay record is
`independent-exhaustive-replay.json`.

## 5. What a width-extension recurrence can and cannot inherit

The encoding changes when the field width changes. A width-n circuit applied
unchanged to the lowest `2n` wires of `E_(n+1)(p,q)` does not generally see the
old packed input, even when both factors already fit in `n` bits.

For the old-pair subdomain, lift the circuit by retaining the `q` wires
`0,...,n-1` and moving every old `p` wire up one position, to `n+1,...,2n`.
The new input positions `n` and `2n+1` are zero on that subdomain. The lifted
circuit computes the old product in the same gapped wire layout. Move the gap
at position `n` to position `2n` using `n` adjacent wire swaps. Each wire swap
has a three-CNOT implementation. Thus the old mappings can be inherited with
`3n` additional NCT gates, using the original `2n+2` data wires.

This alone says nothing about the newly admitted prime pairs. A finite
correction can enumerate those pairs and fix one new mapping at a time by an
output-label transposition. Such a swap preserves previously fixed mappings:
the new desired output is distinct from every previous product, and the
current output of the new source is distinct from the previous outputs by
injectivity. If needed, parity can be repaired by exchanging the outputs of
the two unused source words zero and one.

That is a genuine finite extension procedure, but its correction units are
unrestricted word transpositions. They are not unit-cost NCT gates. A swap of
two arbitrary words can be synthesized along a Hamming path using fully
pattern-controlled bit flips; those use many positive/negative controls and
are also not ordinary NCT gates. A separate restricted-gate synthesis theorem
and cost analysis are required before combining these counts with the `3n`
NCT overhead.

Consequently finite successful widths do not yet supply a uniform polynomial
recurrence. The unresolved obligation is a compact rule that handles all newly
admitted pairs with a proved restricted-gate and generation-cost bound.

## 6. Exact optimum in the separate word-transposition metric

Let `m_n = choose(pi(2^n),2)` be the number of specified descending prime pairs.
Each prescribed multiplication edge decreases the integer word label and the
partial map is injective, so its directed graph consists of disjoint chains.

**Theorem.** The minimum number of unrestricted word transpositions needed by
any permutation extending the partial multiplication map is exactly `m_n`.

Closing each chain separately attains the bound: a chain of `k` required
edges becomes a cycle of `k+1` vertices and uses `k` transpositions.
For the lower bound, every cycle of any completion containing required edges
must also contain at least one unspecified edge; otherwise the prescribed
acyclic graph would contain a cycle. A permutation cycle with `k` required
edges therefore has length at least `k+1` and needs at least `k` transpositions.
Summing over cycles gives the lower bound `m_n`.

If an even extension is required, the exact minimum is
`m_n + (m_n mod 2)`. The parity lower bound forces the next even number of
transpositions. When `m_n` is odd, swapping the unused words zero and one in
the chain completion attains that number while preserving every promise.

At widths two, three, and four, `m_n` is respectively 1, 6, and 15; the even
extension minima are 2, 6, and 16. These are not NCT gate counts. An NCT gate
acts as many word transpositions in parallel; for at least four wires every
ordinary NCT gate is even. Neither metric bounds the other by identifying
one word transposition with one gate.

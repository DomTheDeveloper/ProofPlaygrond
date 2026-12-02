# A shared-word obstruction and its exact finite repair

Author: Dom the Developer

## Finished result

For all distinct ordered prime pairs `p>q` below 16, use the existing
eight-bit top-sentinel terminal

`A(p,q)=16*p + (if q=2 then 14 else q-1)`.

There is **no complete vertex-disjoint family in which every route from
`p*q` to `A(p,q)` is shortest**. A small shared-word obstruction explains
the archived UNSAT result without trusting the solver. The exact minimum
aggregate route length is **64 edges**, compared with Hamming sum 62.
An explicit complete memoryless decoder attains 64, using 79 distinct
eight-bit words and maximum route length seven.

Both the negative statement and the attaining decoder are proved in Lean
4.35.0. The two modules contain 37 audited theorems. Their sources are in
`lean/projects/reverse-route-scaling/` under the RSA directory.

## The obstruction is only two competing demands

Consider these two required routes:

| Pair | Root | Terminal | Hamming distance | Possible shortest penultimate words |
|---|---:|---:|---:|---|
| (11,2) | 22 | 190 | 3 | 62, 158, 182 |
| (13,2) | 26 | 222 | 3 | 94, 158, 218 |

Four of these candidate words are already required terminals:

| Word | Owner |
|---:|---|
| 62 | Terminal of (3,2) |
| 182 | Terminal of (11,7) |
| 94 | Terminal of (5,2) |
| 218 | Terminal of (13,11) |

Disjointness excludes those four words from the competing routes. Each
shortest route must therefore enter its terminal through **the same word
158**. Two vertex-disjoint routes cannot both contain it.

```mermaid
flowchart LR
    A["Root 22"] -->|"two steps"| X["Required word 158"]
    B["Root 26"] -->|"two steps"| X
    X -->|"one bit"| C["Terminal 190"]
    X -->|"one bit"| D["Terminal 222"]
```

The diagram shows the incompatible shortest-route requirements, not a
valid deterministic decoder. The two arrows leaving 158 would prescribe
different next words from the same current state. The source-to-158 arrows
each abbreviate two cube edges.

This explanation uses only the two competing pairs and the four terminal
owners. It is a structural obstruction inside the full 15-pair problem;
it does not require enumerating all route combinations.

## Why the exact overhead is two edges

At least one competing route must avoid 158. For the route from 22 to 190,
excluding 62, 158, and 182 leaves only terminal predecessors whose Hamming
distance from 22 is four. Reaching one of them and then taking the final
edge therefore costs at least five edges. The same argument applies to
26 and 222 after excluding 94, 158, and 218.

Thus at least one of the two distance-three demands must take five or more
edges. Every other demand still obeys its ordinary Hamming lower bound.
The total is at least `62+2=64`. This lower bound applies to arbitrary
competing disjoint one-bit walks, including walks that are not simple.

The finite repair attains it by detouring the `(11,2)` route:

`22 → 23 → 31 → 63 → 191 → 190`.

The flipped coordinates are `0,3,5,7,0`. Bit zero, which already belongs to
the eight-bit word, is temporarily toggled and restored. The first step
increases the distance to the terminal from three to four. This is a
concrete case where always decreasing the endpoint distance cannot satisfy
the complete simultaneous routing requirement.

The `(13,2)` route remains shortest:

`26 → 30 → 158 → 222`.

All other 13 routes are shortest as well. The complete 15-row construction
is in `route_table.md` and `n4_top14_detour_11_2.json`.

## Decoder and factor recovery

`remedyNext` is an explicit function of the current natural word, with
unlisted words fixed. Lean checks that every in-range transition either
changes one bit or is fixed, and that every required route follows this
function to its absorbing terminal.

Seven fixed applications suffice on the promised domain. If
`z=remedyNext^7(N)`, then

`p=z/16; q=(if z%16=14 then 2 else z%16+1)`.

Lean proves recovery of both ordinary primes for every `p,q:Fin16` with
`q<p`. The construction uses no word wider than eight bits and no mutable
route label or phase register. It uses free words in the existing cube,
including words outside the affected pair's shortest-path interval.

## Formal statements

All new declarations are in `ReverseRouteScaling.FourBit`.

`FourBitTopObstruction.lean` proves the exact predecessor sets, their
terminal owners, the forced common word for either shortest route, the
necessary detour disjunction, and the aggregate lower bound. The main
negative declarations are `a_pair_must_detour`, `aggregate_lower_bound`,
and `all_shortest_disjoint_impossible`.

`FourBitTopRemedy.lean` certifies the complete finite route table, genuine
cube edges, disjointness, exact lengths, width preservation, memorylessness,
absorbing terminals, and factor recovery. Its final declarations are
`remedy_decoder_complete`, `remedy_recovers_both_factors`, and
`exact_aggregate_optimum`.

The axiom audit checks all 37 new theorems. Only the standard Lean axioms
`propext`, `Quot.sound`, and `Classical.choice` occur. There are no custom
axioms, unfinished proofs, `native_decide`, or `bv_decide` calls.
`formalization_manifest.json` records source hashes, compilation times,
the theorem counts, and hashes confirming that imported source copies
match the frozen published modules. The detailed audit is in `axioms.log`.

## Evidence and reproduction

`archived_shortest_result.json` and `archived_shortest.smt2.gz` preserve the
original n=4, c=14 question and its UNSAT result. The uncompressed model hash
was checked against the original result metadata. The Lean theorem proves
the mathematical impossibility independently; no SMT answer is an assumption.

`solve_remedy.py` is a bounded eight-bit time-expanded SAT model. It gives
only `(11,2)` two additional steps and leaves every other length at its
Hamming bound. At most one selected route/time position may occupy a word.
The model and its successful witness are archived in
`n4_top14_detour_11_2.smt2.gz` and `n4_top14_detour_11_2.json`.
`verify_obstruction.py` independently checks all numerical claims without
importing Z3 or the solver-building script.

From the repository root:

```sh
python3 problems/rsa/code/reverse-route-scaling/obstruction/solve_remedy.py --detour-p 11
python3 problems/rsa/code/reverse-route-scaling/obstruction/verify_obstruction.py
python3 problems/rsa/code/reverse-route-scaling/obstruction/generate_remedy.py
python3 problems/rsa/lean/projects/reverse-route-scaling/verify.py --lean /path/to/lean-4.35.0/bin/lean
```

Frozen solver inputs are compressed; regeneration writes an uncompressed
`.smt2` model. The Lean certificate generator writes into the scaling proof
project. The integrated receipt at `../lean-verification.json` is authoritative
for the complete publication; this directory also preserves the component
verification stage.

## Consequence for scaling

The universal claim that the top-slot encoding always admits a complete
family of individually shortest disjoint routes is false: width four is
already a counterexample. The previously proved all-width encoding
validity does not imply this stronger graph property.

The counterexample does not prohibit complete memoryless routing; the
64-edge repair explicitly provides it at the same width. The positive
five-bit result and this negative four-bit shortest-packing result also
show why those finite cases cannot establish a universal shortest-routing
pattern by monotone extrapolation.

No experiment here uses operands above four bits. No result here settles
the existence, description size, synthesis cost, or route complexity of an
8192-bit decoder. Those require additional uniform theorems. The 64 count
measures nontrivial graph moves, not circuit gates or total synthesis cost.

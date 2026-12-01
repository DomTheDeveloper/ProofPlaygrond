# The supergraph: one root, one leaf, no escape — and it's never slower than its best member

A correction and a better model. Earlier I searched the **bit-circuit node graph**
and found it exponential (treewidth `K(k,k)`). That was the **wrong graph for
search** — it kills individual *nodes*. The right object is the **supergraph** over
candidate *states*, where a single move kills an entire **path / family**, and
where every known engine is a path. Built and measured in
[`code/supergraph.py`](code/supergraph.py).

## The model

- **Root** = the state *"the factor lies in `(1, ⌊√N⌋]`"*.
- **Leaf** = `FOUND(p)` — a single sink.
- **Every path leads to the leaf. No escape.** The engines only ever prune states
  that provably cannot contain the factor, so the true factor's path always
  survives (soundness).
- **Each engine is a root→leaf path**, and the supergraph is their amalgamation —
  so it is **never slower than its best member**: you follow the best available
  path. (This is the honest version of "combine them all"; it does not compare
  `x` vs `y`, it *contains* both.)

## Path-killing, not node-killing

The power is that one move removes a whole family:

- **Directional (sawtooth) step** — test the lower half of the interval; the factor
  is in exactly one half, so **kill the other half** ("be sure about a direction").
  `log √N` steps.
- **Pollard–Strassen product tree** — test an *entire* interval at once:
  `f(X)=∏_{j=1}^{m}(X−j)` multipoint-evaluated (reusing the repo's verified
  `hh_collision._product_tree`/`_evaluate`) at block starts; a nontrivial
  `gcd` with `N` exposes a factor in a `√`-sized family. Kills `√W` candidates in
  `Õ(√W)` ring operations.
- **Sieve step** — kill whole residue classes inside the surviving interval.

## Measured: it reaches the best deterministic exponent

Ring operations (multipoint-evaluation units — the standard Pollard–Strassen
measure) vs factor bit length:

| factor bits | 12 | 16 | 20 | 24 |
|---|---:|---:|---:|---:|
| directional (sawtooth) | 221 | 1 088 | 3 675 | 14 244 |
| Pollard–Strassen (one sweep) | 170 | 747 | 2 846 | 11 037 |

Fitted: both `2^{~0.25·b} = N^{1/4}` — the classic deterministic exponent — and both
factor every instance. (The `HALT` guard fires if it ever looks sub-exponential;
it does not. Wall time carries extra factors because `_mul` is Kronecker/Karatsuba,
not FFT; the `N^{1/4}` is in *ring operations*, which is the standard measure.)

So the supergraph is **vastly faster than the bit-circuit node search** (`N^{1/4}`
vs exponential) — because it kills paths/families, not nodes. And it is exactly
**"never slower than its best member"**: here it *is* Pollard–Strassen.

## The engine registry (paths in the one graph)

| engine | path | cost | det. |
|---|---|---|:--:|
| trial division | walk divisors | `O(√N)` | ✔ |
| Fermat / sawtooth midpoint | walk `a` from `√N` | `O(gap)` | ✔ |
| directional comparator | `log√N` halvings, each a `√`-interval test | `Õ(N^{1/4})` | ✔ |
| Pollard–Strassen product tree | one multipoint sweep | `Õ(N^{1/4})` | ✔ |
| **Harvey–Hittmeir covering sieve (this repo)** | covering rows + order-guard collision | `Õ(N^{1/5})` | ✔ |
| Pollard rho | cycle in `x↦x²+1` | `O(N^{1/4})` | ✘ |
| GNFS | smooth relations → linear algebra (separate subgraph) | `L_N[1/3]` | ✘ |
| Shor | quantum period-finding | `poly(b)` | ✘ |

The repo's **HH covering sieve is a faster deterministic path at `N^{1/5}`**, so the
deterministic supergraph is `N^{1/5}` (not `N^{1/4}`); GNFS `L[1/3]` and Shor
`poly(b)` are faster paths living in their own subgraphs (sieving + linear algebra
over `F₂`; quantum period-finding) — registered, reached when you walk them.

## Honest boundary

This is the right, fast graph model, and it vindicates the "combine everything"
instinct — but it **does not escape exponential**. The best *deterministic* path
known is still `N^{1/5}` (HH) / `N^{2/9}` (Hittmeir); the best *path at all* is GNFS
`L[1/3]` (heuristic) or Shor `poly(b)` (quantum). The supergraph is as fast as
whatever path you can build; it adds no exponent that number theory hasn't already
found. The two graphs are different objects: the **bit circuit** (node level,
treewidth `Θ(k)`, exponential — see [`FAST-FACTOR.md`](FAST-FACTOR.md)) is the wrong
one for search; the **state supergraph** (path level, `N^{1/4}` measured here) is the
right one, and its floor is the best engine you register.

**Next:** probabilistic edges (a Pollard-rho cycle move, ECM curves) — added to the
same root→leaf graph once the deterministic backbone is in place, as requested.

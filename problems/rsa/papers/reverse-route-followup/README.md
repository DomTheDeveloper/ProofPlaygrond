# Exact Degree Laws and Optimal Autonomous Routes for Prime Multiplication

By **Dom the Developer** · December 2, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Claim register](CLAIMS.md) ·
[Lean project](../../lean/projects/reverse-route-followup/) ·
[Code](../../code/reverse-route-followup/) ·
[Data and verification](../../artifacts/reverse-route-followup/)

## Current status: the scaling publication

[Precision Doubling and the Cost of Reverse Multiplication](../reverse-route-scaling/)
now closes every formal connection in the all-width degree argument:
[OddPartnerDegree.lean](../../lean/projects/reverse-route-scaling/OddPartnerDegree.lean)
proves the actual odd modular-partner classification end to end, including its
8192-bit corollary. The four-bit top-slot code-14 negative result is now a
[Lean obstruction theorem](../../lean/projects/reverse-route-scaling/FourBitTopObstruction.lean),
with a [complete repair of exact aggregate cost 64](../../lean/projects/reverse-route-scaling/FourBitTopRemedy.lean).
The repair uses 79 existing eight-bit words and at most seven steps for all
15 promised pairs.

The new [integrated receipt](../../artifacts/reverse-route-scaling/lean-verification.json)
audits **196 new public theorems: 128 degree, 37 routing, and 31 precision**.
[NewtonPartner.lean](../../lean/projects/reverse-route-scaling/NewtonPartner.lean)
proves precision doubling for a supplied odd operand; its
[8192-bit measurements](../../artifacts/reverse-route-scaling/arithmetic/kernel_benchmark.json)
are modular-partner evaluations. An efficient uniform selector of ordinary
factors from `N` alone remains open. The original PDF, 225-theorem receipt,
and five-bit construction below retain their original scope.

This follow-up resolves the all-width algebraic-degree pattern observed in the
[reverse-route atlas](../reverse-route-atlas/) and constructs larger autonomous
decoders. Its original degree classification had a complete written proof. The finite
decoders, their stated optimality bounds, the general factor encoding, and the
modular graph classification have completed Lean proofs in this project's
original source set. The claim register identifies the later proof modules
that close the degree argument.

## A complete five-bit decoder with no additional state bits

For every distinct prime pair `2 <= q < p < 32`, the input is the ten-bit word
`N = p*q`. One fixed function of the current word follows a one-bit route to

```text
E(p,q) = 32*p + (30 if q=2 else q-1).
```

All 55 routes are vertex-disjoint and individually Hamming-shortest. Their
aggregate length is **316 edges**, they occupy **371 words**, and the longest
route has **nine steps**. Terminals and unused words are fixed points, so the
same transition can be applied nine times to every promised input. The terminal
word `z` returns `p = z // 32` and `q = 2 if z % 32 == 30 else z % 32 + 1`.
There is no origin register, route mask, phase input, or extra data bit.

| Input | Factors | Certified route |
| ---: | ---: | --- |
| 6 | 3, 2 | 6 → 70 → 78 → 110 → 126 |
| 38 | 19, 2 | 38 → 54 → 118 → 630 → 638 |
| 221 | 17, 13 | 221 → 157 → 29 → 13 → 12 → 524 → 556 |
| 899 | 31, 29 | 899 → 897 → 896 → 900 → 908 → 924 → 956 → 1020 |

The total 316 is optimal over **all 32 constant choices** for the code of 2,
while the odd-prime code remains `q-1` and routes use one-bit edges and distinct
vertices. This does not optimize over every possible encoding or graph model.
All constants except 14 have aggregate Hamming lower bound at least 316.
Constant 14 has Hamming sum 314, but two forced detours raise its disjoint-route
lower bound to 318. The code-30 witness attains 316.

The earlier code-0 encoding has exact optimum 330: its Hamming sum is 328 and
the route from 38 requires two additional edges. Changing the encoding removes
that obstruction. The four-bit raw and code-0 decoders have exact totals 54 and
69, respectively; the intermediate five-bit code-26 construction has total 318.

## A general encoding pattern

For every width `n >= 2`, set `b = 2^n` and reserve `c_n = b-2` for the smaller
factor 2. Encode the other smaller factors by `q-1`. If `2 <= q < p < b`, then
`q-1 < b-2`, so the reserved slot is always free, even when `b-1` is prime.
The packed word fits in the original `2n` bits and decodes both factors.
For distinct primes, its terminals are separated from every product root.

These are all-width encoding theorems. The routing evidence is width dependent:
the archived four-bit search for the same top-slot rule (`c=14`) reported
**UNSAT** for all-shortest disjoint packing, while the five-bit `c=30`
construction is certified positive. The later
[formal obstruction and repair](../reverse-route-scaling/)
prove that two four-bit shortest routes compete for word 158 and that a
64-edge family with one detour is optimal. Thus valid endpoint encoding does
not imply simultaneous shortest routing at every width, while the repair
shows that the four-bit case still permits complete current-word routing.

## The exact degree pattern, proved for every width

For odd `N` and precision `k >= 3`, define the modular partner map
`F_N,k(p) = N * p^(-1) mod 2^k` on odd input words. Its degree is the maximum
squarefree algebraic-normal-form degree among its Boolean output coordinates.

| Target residue | Exact degree |
| --- | --- |
| `N mod 8` is 1 or 7 | `max(1, k-3)` |
| `N mod 16` is 5 or 11 | `max(1, k-4)` |
| `N mod 16` is 3 or 13 | `max(1, k-5)` |

The proof uses an invertible affine sign normalization to the principal-unit
map `G_a,m(x) = (a-x)/(1+4x) mod 2^m`. Its highest-bit correction satisfies
`h_m(v,t) = A_m(v) XOR t*(1 XOR h_(m-1)(v))`. Involutivity makes the remainder
`A_m` invariant under the lower-width partner map. For odd `a`, that map pairs
all inputs without fixed points, forcing the full ANF coefficient of `A_m`
to vanish. Three exact initial bit functions then give the three growth laws.

The [full proof](../../artifacts/reverse-route-followup/degree/degree_theorem.md)
is independent of finite fitting. An additional exhaustive audit checks every
odd target and odd operand at precisions 3 through 11: **1,398,096 pairs**, with
no mismatch. This project's modular identities, explicit ANF semantics, and
conditional degree inductions are Lean checked. The final bit-coordinate,
pairing, base-function, and affine-normalization connections are now checked in
the [scaling Lean project](../../lean/projects/reverse-route-scaling/), culminating
in `oddPartner_degree_all_width`. Its separate
[receipt](../../artifacts/reverse-route-scaling/lean-verification.json)
records the completed end-to-end theorem; the original receipt remains unchanged.

## Four modular templates

Odd multiplication gives the conjugacy
`F_(a*a*N,k)(a*p) = a*F_(N,k)(p) mod 2^k`. For `k >= 3`, two odd targets are
conjugate under this multiplicative relabelling exactly when they agree modulo
8. These are four classes under the specified relabellings, not a claim of four
unlabelled graph-isomorphism types. A target congruent to 1 modulo 8 has exactly
four fixed residues; the other targets have none. Every remaining vertex lies
in a two-cycle.

This classifies modular partner graphs. It does not preserve ordinary factor
bounds, unreduced integer products, or one-bit Hamming adjacency. Moreover,
starting this particular partner transition at `N` gives the trivial orbit
`N ↔ 1`. The efficient selection of the exact nontrivial factor pair remains
open.

## Verification and reproduction

The standalone Lean 4.35.0 project uses the standard library and three local
foundation modules from the earlier atlas. The final verifier compiles the
published sources, audits **225 new public theorems** (232 declarations including
seven private lemmas), and runs the ordinary Lake build. Only `propext`,
`Quot.sound`, and `Classical.choice` occur in the audited dependencies. No
unfinished proofs, added axioms, or native decision shortcuts are admitted.

From the repository root:

```sh
python3 problems/rsa/code/reverse-route-followup/verify_results.py
python3 problems/rsa/code/reverse-route-followup/audit_degree.py
python3 problems/rsa/lean/projects/reverse-route-followup/verify.py --lean /path/to/lean-4.35.0/bin/lean
```

[Build receipt](../../artifacts/reverse-route-followup/lean-verification.json) ·
[Independent route checks](../../artifacts/reverse-route-followup/independent-verification.json) ·
[Degree audit](../../artifacts/reverse-route-followup/degree/exhaustive_degree_audit.json)

The transition tables were constructed from known bounded prime pairs. Their
short execution paths do not establish efficient uniform table synthesis or
polynomial-time factorization. No general factoring lower bound or priority
claim is made. Prepared with AI assistance.

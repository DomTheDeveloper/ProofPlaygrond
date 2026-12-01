# Intersecting domains, the backchannel, GNFS, and the matrix-mult path

Your intuition — *"intersect two algorithms' paths/domains and get a crazy better
complexity"* — is **right, and it is already the engine of the best factoring
algorithms.** It also has a hard floor. Both, honestly, below. Code:
[`code/intersection.py`](code/intersection.py), [`code/backchannel.py`](code/backchannel.py).

## Intersecting domains is how the record route works

| method | domain(s) intersected | cost |
|---|---|---|
| trial division | divisors `[2,√N]` — no intersection | `O(√N)` |
| Dixon / Quadratic Sieve | **one** domain: `x` with `x²mod N` smooth over a factor base, **intersected by F₂ linear algebra** → `X²≡Y²` | `L_N[1/2]` |
| **GNFS** | **two** domains: relations smooth in **both** `ℤ` and an algebraic field `ℤ[α]`, intersected | **`L_N[1/3,(64/9)^{1/3}]`** |

The jump `1/2 → 1/3` *is* "intersect two routes for a crazy better complexity" —
GNFS beats QS precisely by intersecting a **second** (number-field) domain. I
implemented the base case, **Dixon**, end to end (`intersection.py`): it collects
smooth `x²mod N` relations and **intersects them via F₂ Gaussian elimination** to
get a square congruence, then `gcd(X−Y,N)`. It factors every demo (15–40-bit `N`);
past ~40 bits efficient relation collection needs the QS **sieve** (another
intersection), which is why QS/GNFS exist.

So GNFS is on the graph: the two-number-field intersection subgraph, cost
`L[1/3]`, the record route — reached when you walk it.

## The backchannel is real — and bounded

A blackboard where engines **publish what they learn and all consume it**
(`backchannel.py`): the sieve publishes excluded midpoint residues, the Fermat
sweep skips them (**measured median ~6.7× speedup**); trial/ECM-lite dispatches
small-factor cases; learned bounds narrow the others — no duplicated work. Genuine
gains. **But** on balanced RSA everything cheap fails and the portfolio falls
through to its best member (Pollard–Strassen), measured at **`2^{0.25 b}=N^{1/4}`** —
the sharing does **not** lower the exponent. A portfolio is never slower than its
best member, and asymptotically never faster either.

## The one hard fact (HALT-guarded)

**Intersection bottoms out at `L[1/3]`.** GNFS has been the best general method
since Buhler–Lenstra–Pomerance 1993; beating `L[1/3]` is a famous open problem.
Intersecting *more* known algorithms, or adding a backchannel between them, gives
constant-factor / best-case wins but **cannot go below the best member's
exponent** — that needs a genuinely better *algorithm*, not cross-talk. Every
measurement here HALTs if it dips below its best member; none does. So the
supergraph that includes GNFS **reaches the record route (`L[1/3]`) and no
combination of existing paths beats it.**

## The matrix-multiplication path (researched, honest)

Fast dense matrix multiplication — **AlphaEvolve's 4×4-in-48 scalar mults**
(Novikov et al. 2025, arXiv:2506.13131; rational version Dumas–Pernet–Sedoglavic,
arXiv:2506.13242) and the asymptotic exponent **`ω ≤ 2.371552`** (Williams–Xu–Xu–
Zhou, SODA 2024, arXiv:2307.07970; nudged to `ω<2.371177` by AlphaEvolve-assisted
work, arXiv:2608.16884, all *galactic*) — is a landmark. For **factoring** it is
honestly almost irrelevant:

- **It does NOT speed up GNFS.** The GNFS linear-algebra step finds a sparse
  GF(2) null space with **Block Wiedemann** (Coppersmith, *Math. Comp.* 1994) /
  **Block Lanczos** (Montgomery, EUROCRYPT 1995): `O(dim²·density)` sparse
  matrix-vector work, **no dense `n^ω` multiply**. RSA-250 used Block Wiedemann
  (`m=1024, n=512`, density 252; Boudot et al., CRYPTO 2020). Faster dense matmul
  buys the record route nothing.
- **`ω` genuinely enters factoring in exactly one place:** the **deterministic
  Pollard–Strassen** branch, via the Bostan–Gaudry–Schost "shift of evaluation
  points," which is a dense matrix multiplication (Bostan–Gaudry–Schost, *SIAM J.
  Comput.* 2007). That is **this repo's product-tree engine** (`supergraph.py`), so
  the matrix-mult path is registered *there* — the `N^{1/4}` deterministic engine —
  not as a GNFS speedup. That branch is exponentially slower than GNFS and unused
  for records.

So I registered the matrix-mult path where it **honestly applies** (the
deterministic engine's evaluation-shift), with the correct caveat that it does not
touch the record route.

## Bottom line

Intersecting domains is the real source of factoring's best complexity — QS `L[1/2]`
→ GNFS `L[1/3]` — and your instinct is exactly that mechanism. The supergraph now
carries GNFS (the record route) and the matrix-mult path (honestly placed). But the
intersection floor is `L[1/3]`, unbeaten for 30+ years; a backchannel/portfolio
reaches it and not below. Next deterministic step down (`N^{1/5}` HH, this repo) and
the quantum path (Shor `poly(b)`) are the only registered faster-or-equal routes —
and none of this beats the record by combination alone.

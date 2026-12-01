# The sub-L[1/3] frontier — an honest correction and the real open problem

**Correction first.** Earlier I wrote that balanced RSA is "out of reach" and implied
no sub-L[1/3] classical factoring method exists. That was an overstatement and it is
withdrawn. The accurate statements are:

- **No sub-L[1/3] classical factoring algorithm is currently *known*.** GNFS,
  `L[1/3, (64/9)^(1/3)]`, has stood since 1993.
- **Nobody can prove one does *not* exist.** There is **no proven super-polynomial
  lower bound** on classical factoring — not sub-L[1/3], not sub-exponential, not even
  super-polynomial. Factoring's hardness is entirely **conjectural**.
- So "find a sub-L[1/3] method" is a genuine **open problem**, and it **could** have a
  positive answer. What I will not do is fabricate one: a claimed method only counts
  when its statement and proof are checkable, and this note is scrupulous about the
  difference between "known," "conjectural," and "refuted."

## Why factoring is not known to be hard

The decision form of factoring ("does N have a nontrivial factor ≤ k?") is in
**NP ∩ coNP**: a YES is certified by a factor, a NO by the full prime factorization
(with Pratt primality certificates; primality is even in P, AKS 2002). A problem in
NP ∩ coNP is believed **not** NP-complete (that would force NP = coNP), so factoring is
a leading candidate **NP-intermediate** problem, and it is in BQP (Shor). None of this
proves it is hard; there is simply **no lower bound**. Polynomial-time *classical*
factoring is not excluded by any theorem.

## Where the 1/3 comes from (so we know what to beat)

GNFS collects **relations** — values whose two algebraic norms are both `B`-smooth. The
density of `y`-smooth numbers up to `x` is `u^{-u(1+o(1))}` with `u = log x / log y`
(Canfield–Erdős–Pomerance 1983; the Dickman ρ). Total cost ≈ (region needed for enough
relations) × (per-candidate work), and you jointly balance the factor-base size `B`, the
norm sizes, and the sieving region against that `u^{-u}` smoothness probability. NFS's
trick — replace one large number by **two much smaller norms** — rebalances the same
optimization from the `L[1/2]` regime (QS, CFRAC, class-group methods) to the
**cube-root** regime: the optimal polynomial degree grows like `(3 log N / log log N)^{1/3}`
and the log-cost minimizes to an `L[1/3]` quantity. The `1/3` is a direct consequence of
"`u^{-u}` smoothness + two balanced norms." (Buhler–Lenstra–Pomerance 1993; Pomerance,
*A Tale of Two Sieves*, 1996.)

**What would have to change to beat it.** Index-calculus / sieve methods are believed
stuck at `L[1/3]` *because they draw relations from smoothness*, whose density obeys that
fixed law. Beating `L[1/3]` needs either a fundamentally different (non-smoothness) source
of relations, or a different paradigm. Crucially: **there is no theorem that index
calculus cannot beat 1/3** — it is "no known method," not "proven impossible."

## The candidate attacks, with honest status

| Approach | Best complexity | Status |
| --- | --- | --- |
| **GNFS** (baseline) | `L[1/3, 1.923]` | the bar to beat |
| **MNFS** (multiple fields, Coppersmith 1993) | `L[1/3, 1.902]` | real, tiny constant win; still `1/3` |
| **Class-group / CVP methods** | `L[1/2]` | *worse* than NFS (Schnorr–Lenstra 1984; Lenstra–Pomerance 1992) |
| **Schnorr 2021 "lattice factoring"** | claimed to "destroy RSA" | **refuted in practice**: Ducas' implementation fails even at ~40 bits; does not scale (Schneier 2021; arXiv:2308.07804) |
| **Rank-3 lattice / 2nd vector (Gao et al., Dec 2025, arXiv:2512.19076)** | `O(N^{1/5} · polylog)` | *fully exponential*, log-factor improvement in the deterministic `N^{1/5}` line — nowhere near `L[1/3]` |
| **Deterministic line** (Pollard–Strassen `N^{1/4}` → Hittmeir `N^{2/9}` → Harvey `N^{1/5}`, arXiv:2010.05450; Umans–Wang conditional `N^{1/6}`, arXiv:2511.10851) | `N^{1/5}`..`N^{1/6}` | **exponential**, a *different and slower* line than `L[1/3]`; `N^{1/5}=2^{b/5}`. Umans–Wang is conjectural and its rank-1 route was **partially refuted** (He–Sahai 2026, arXiv:2608.06681) |
| **Quantum (Shor 1994; Regev 2023, arXiv:2308.06572)** | polynomial | the **only known** route below `L[1/3]` — but **quantum, not classical**, so outside this question |

The recurring trap, worth stating once more: the deterministic `1/5`/`1/6` exponents are
**exponential in bit length**, hence *far above* (slower than) `L[1/3]`, not below it.
"1/3 vs 1/5" is not the same scale.

### The 2026 Lean "subexponential deterministic factoring" artifact

A 2026 artifact (the `SubexponentialDeterministicFactoring` Lean 4 repo, Rudich &
Rousseau; announced by E. Glazer; Lean code reportedly AI-generated, crediting Claude) is
circulating as "factoring proven subexponential." Treated honestly as *claimed, not
established*, for reasons that each independently deflate the headline:

- it reportedly formalizes only the **smallest-prime-factor sub-problem**, not full
  factorization;
- with **"galactic" constants** (`C_k · 2^{n/k}` per fixed `k`), so no practical or clean
  unconditional bound;
- reportedly **conditional on an unproved `√log log` auxiliary conjecture**;
- Lean certifies a **formal statement** whose faithfulness to the informal theorem the
  authors say they did **not audit** (and the English proof reportedly has errors);
- all against a 2026 backdrop of a real Lean **kernel soundness bug** (the "Collatz is
  false" incident), so "Lean-verified" that year is not automatically dispositive.

Even taken at face value it does **not** claim to break RSA, is **not** sub-L[1/3] in the
sense that matters (it is the deterministic-exponent track, exponential), and is **not**
peer-reviewed or independently audited. (I have a separate investigation of its actual
theorem statement in progress; this section states only what is currently supportable.)

## Honest bottom line

- Is a sub-L[1/3] classical method an open problem? **Yes.**
- Could it exist? **Yes — not ruled out by any proof.**
- Is there a credible current classical lead? **Essentially none**: class-group/CVP are
  `L[1/2]`; Schnorr is refuted; the deterministic line is exponential and conditional at
  its frontier; the only genuine sub-`L[1/3]` route (Shor/Regev) is quantum. The honest
  posture is *open and unproven in both directions* — which is exactly why claims here
  must be checkable, and why this repo's verified-or-abstain discipline matters most
  precisely on this question.

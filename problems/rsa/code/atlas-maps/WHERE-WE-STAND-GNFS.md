# Where we stand vs GNFS — an honest consolidation

This note consolidates the many sawtooth/sieve results in this program and states
plainly what they do and do not establish. Short version: the mathematics is
real, elegant, and verified; **none of it improves on GNFS for a general balanced
semiprime, and RSA-280 is not factored.** Even the source research records say so
("cannot substantiate a general end-to-end improvement over GNFS"; "the speedups
use different baselines and cannot simply be multiplied together"). This document
agrees with that honest half and corrects the overstated half.

## 1. The verified results, placed on the real ladder

Every item below is correct and machine-checked in this repo. The right-hand
column is the honest asymptotic class for a *general balanced* `N=pq`.

| Result (verified) | What it is | Honest class |
| --- | --- | --- |
| Dedekind `(p+q)^2=12ND+5N-1` | exact factor-sum oracle | factoring-equivalent to evaluate |
| Collision `C(N)=(2p-1)(2q-1)` = Pillai gcd-sum | exact `p+q` oracle | factoring-equivalent |
| Spectral `R_N(1)=phi(N)` / conic `K_N(a)` | exact `phi`/gap oracle | factoring-equivalent |
| Binomial content `C_N(K)=N/gcd(N,K!)` | three-state comparator | **= Pollard–Strassen `N^{1/4}`** |
| Signed-gap torus (conic DLP) | executable | `N^{1/4}` |
| Shared-tooth / Lehman–Hart multiplier | executable | `N^{1/3}` (worse than the box) |
| DIST exclusion atlas | public exclusion certs | covers `~N^{1/4}`-wide intervals; wall below |
| Order-finding (Harvey–Hittmeir) | executable toy | `N^{1/5}` |
| Class group (Schnorr–Lenstra) | executable toy | `L[1/2]` |
| **GNFS** | the record | **`L[1/3,1.923]` ≈ `2^83` at 928 bit** |

Two honest facts organize the whole table:
- The **exact identities** (Dedekind, collision/Pillai, spectral, conic) are all
  *factoring-equivalent to evaluate* — computing any one is as hard as factoring.
- The **executable methods** all land at `N^{1/4}` (box, torus, binomial),
  `N^{1/3}` (Lehman/Hart shared-tooth), or `N^{1/5}` (order-finding) — every one
  **above** GNFS's `L[1/3]`. The binomial route is provably the box
  (`C_N(K)=N/gcd(N,K!)`, Pollard–Strassen).

## 2. Why the reported "improvements" are not GNFS improvements

The measured speedups are genuine but are **constant factors against weak
baselines**, and do not compose:

- `49.9x` recovery, `482x` candidate compression, `358.7x` evaluation, `7.87x`
  runtime, `4x` predicate reuse — each is measured against *contiguous traversal*
  or *direct counting*, not against GNFS, and (as the source notes state) they use
  different baselines and cannot be multiplied.
- **"QS 9.04x faster than NFS on a 280-bit input" is a small-input artifact.** At
  280 bits (~85 digits) the quadratic sieve is genuinely competitive with — often
  faster than — an unoptimized NFS; the GNFS asymptotic advantage only appears
  around 100–120+ digits. 280 bits is **not** the 928-bit RSA-280 challenge, and
  this timing says nothing about it. (The source note says exactly this.)
- **Structured 2048-bit recoveries are special-family wins** (smooth `p±1`, close
  primes, small `d`, ROCA-like structure), not general balanced RSA. That is a
  weak-key advantage, already catalogued in the self-challenge suite, not a dent
  in GNFS.

No combination of these changes the exponent. A product of constant factors is a
constant factor.

## 3. "It finds q directly" / the information-intersection theorem

The set-theoretic statement is true and trivial: if certified sets `A_i` each
contain `q`, then `q ∈ ∩ A_i`, and if the intersection is a singleton it is `q`.
That is the *definition* of narrowing a search; it is not a factoring method.

The content that would matter is **efficiency + completeness**, and that is
exactly what is *not* established (the source note concedes "we have not yet
established efficient collective completeness"). Concretely, measured in this
repo:
- the **exact** oracles (`phi(N)`, `p+q`, `p-q`, `R_N(1)`) each determine `q`
  outright — because they are factoring-equivalent; evaluating them is the whole
  problem;
- the **efficient** public certificates do not isolate `q`: the residue sieve has
  exact surviving density `prod (ell+(N|ell))/(2 ell)` (non-vanishing per prime),
  and the DIST atlas covers only `~2^-221` of the RSA-280 domain. Their
  intersection stays exponentially large with polynomial work.

So "collectively sufficient" (information-theoretic, trivial) is not "efficiently
complete" (open, and the entire difficulty).

## 4. What would actually be an improvement

One thing, sharply defined by all this machinery and unchanged throughout:

> a **public, polynomial-time** computation that narrows the factor region (or the
> gap) with **vanishing density** — equivalently a cheap surrogate for one of the
> factoring-equivalent oracles, or a certified two-sided distance bound
> `L(N,x) ≤ |q-x| ≤ U(N,x)` with `U-L = o(sqrt N)`.

None is known; the residue/atlas density is provably non-vanishing. Such a thing
would itself be the breakthrough, and it is the only door every route here
reduces to. Until then: GNFS remains the only feasible route to `p`, and RSA-280
stands.

## 5. What to preserve as genuine

The real, bankable output of this program is a large, verified, elegantly unified
family of **exact factoring-equivalent identities** and **public exclusion
certificates**, each honestly placed:
`UNIFIED-SEARCH` (one skeleton, two laws), `BEAT-L13` (the `1/3` floor),
`BELOW-THE-BOX` (class group / order-finding), `EXACT-CANCELLATION` (Dedekind),
`PUBLIC-FACTOR-SUM` (Pillai/Gauss), `SIGNED-GAP-AND-DIST`, `DISTANCE-ATLAS`,
`SHARED-TOOTH-SIEVE`, `BINOMIAL-CONTENT`. That is worth having on its own terms —
without the GNFS claim, which the evidence does not support.

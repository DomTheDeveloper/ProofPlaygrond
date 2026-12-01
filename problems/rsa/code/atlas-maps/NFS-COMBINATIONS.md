# Combining NFS with other strategies — what actually helps, and what cannot

An honest map of how the Number Field Sieve combines with the rest of the toolbox,
which "more general / advanced" NFS variants exist, and why the atlas ideas
(prime-recurrence, sawtooth) do **not** combine with NFS to beat its complexity.
Runnable parts are in [`nfs_pipeline.py`](nfs_pipeline.py); the asymptotics are
sourced below. The one-line verdict up front, because it governs everything:

> **No sub-exponential improvement over GNFS is currently known** (and none is
> proven impossible — see SUB-L13-FRONTIER.md). The fastest known classical
> factoring is still heuristic GNFS at `L[1/3, (64/9)^(1/3)] = L[1/3, 1.923]`,
> unchanged since 1993. Every "advance" below is a constant-factor tweak, an
> amortization, a different problem (DLP), or pure engineering (GPUs). RSA-2048
> remains far beyond any known classical method.

`L_N[a,c] = exp((c+o(1))(ln N)^a (ln ln N)^(1-a))`; all NFS complexities are heuristic.

---

## 1. The two combinations that are real: ECM × NFS

These are standard in CADO-NFS / YAFU and are the backbone of `factor_pipeline`.

**(a) ECM pretest, before the sieve.** Sieve/NFS cost depends on the size of `N`,
not its factors; ECM cost depends on the size of the *smallest* factor. So you
always strip small/medium factors first with a calibrated amount of ECM (a
"t-level" ≈ pull factors up to t digits, sized to the target) before committing to
NFS, because a 40-digit factor is orders of magnitude cheaper to pull with ECM than
to grind through NFS. Our pipeline does exactly this: `trial → p-1 → rho → ECM
pretest (ecm_escalate, t sized by bits) → SIQS/MPQS → NFS`, so NFS is only ever
handed a hard *balanced* cofactor. (Refs: GMP-ECM man page; EUROCRYPT 2009
cofactorization — "ECM is becoming one of the most important steps in the entire
NFS process.")

**(b) ECM cofactorization, inside the sieve.** During relation collection, each
sieve hit `(a,b)` has factor-base primes divided out, leaving a cofactor up to the
large-prime bound on each side. Splitting those cofactors into large primes is done
by batch small-prime division → p±1 → **ECM** on the medium residuals. CADO-NFS
uses the Bouvier–Imbert mixed-representation ECM with small hard-coded B1/B2 as this
backend inside its siever `las`. This is internal to GNFS and is CADO's job; our
`cado_nfs_plan` documents it rather than reimplementing GNFS. (Refs: Bouvier–Imbert,
ePrint 2018/669; De Micheli–Gaudry–Pierrot, arXiv:2006.06197 (RSA-240); the 2026
GPU RSA-896 run used GPU-ECM cofactorization, lpb 37/40, mfb 74/120.)

Both are *pipeline/engineering* combinations. Neither changes the `L[1/3,1.923]`
exponent; they remove the ways a run would otherwise waste time on easy factors.

---

## 2. Combining across many N: batch NFS / the factorization factory

This is the one place "combine with other N" genuinely lowers *per-key* cost, and it
is directly relevant to our `codes/` bank of same-size challenge numbers.

- **Factorization factory** (Coppersmith 1993, *Modifications to the NFS*): a single
  large `L[1/3]` precomputation shared across many `N` of the same size drops the
  per-number RAM-model constant from **1.923 to 1.639**.
- **Batch NFS** (Bernstein–Lange, SAC 2014, ePrint 2014/921): the area–time (AT)
  reformulation. A circuit of area `L^1.181` factors `L^0.5` keys in time `L^1.022`,
  i.e. **per-key AT `L^1.704`** vs the single-key `L^1.976` — a real ~`L^0.27` AT win
  per key, with the bottleneck shifting to low-memory (early-abort ECM) smoothness.

`batch_factory_estimate(bits, count)` reports both models. **The honest caveats:**
the RAM-model factory gain largely *evaporates* in the realistic AT model; the
factory needs `count ≫ 1` same-size moduli and a huge shared precomputation; and it
has **never been used at scale for RSA** (the one real factory deployment,
Kleinjung–Bos–Lenstra 2014, shared setup across 17 *Mersenne* numbers — SNFS, not
RSA). So batching our challenge bank is asymptotically favorable in op-count and does
not make the bank cheaply factorable.

---

## 3. "More general / advanced" NFS — the variants, precisely

| Variant | Constant `c` in `L[1/3,c]` | Helps integer factoring? |
| --- | --- | --- |
| **GNFS** (general) | 1.923 `=(64/9)^{1/3}` | the baseline for RSA |
| **MNFS** (multiple number fields, Coppersmith 1993) | **1.902** | **yes — the only factoring constant win**, a tiny drop |
| **SNFS** (special form) | 1.526 `=(32/9)^{1/3}` | **no for RSA** — see below |
| **TNFS / exTNFS** (tower / extended tower) | ~1.747 and below | **no — discrete-log only** |

- **SNFS** needs `N` to be a value of a low-degree polynomial with *small*
  coefficients (e.g. `a·b^n+c`, `r^e±s`; Mersenne is the model). An RSA modulus is a
  product of two random primes chosen to have no such structure, so no small-
  coefficient polynomial has `N` as a value (beyond the useless degree-1 case = GNFS).
  SNFS records run far ahead in bit-length but say nothing about RSA.
- **TNFS/exTNFS** improve discrete logarithm in extension fields `GF(p^n)`, `n>1`
  composite (they build a tower from the extension degree). Integer factoring is
  effectively `n=1`: there is **no tower to build, zero asymptotic gain**. (Refs:
  Kim–Barbulescu CRYPTO 2016; Kim–Jeong ePrint 2016/526. They reshaped pairing-based
  crypto, not factoring.)

So the most "advanced" NFS still available to RSA is MNFS at 1.902 — a ~1% constant,
not a new regime.

---

## 4. Prime-recurrence and sawtooth × NFS — why they do not combine for a speedup

This is the honest answer to "can we fold the atlas's prime-recurrence or sawtooth
search into NFS to get a more powerful method." **No — they are different paradigms,
and nothing the atlas supplies lowers NFS's `L[1/3]`.**

- **NFS is a smoothness-relation method.** It wins by finding many `(a,b)` whose two
  algebraic norms are *smooth*, then doing linear algebra over GF(2). Its cost is set
  by smoothness probability and matrix size. There is no "interval containing the
  factor" and no row/cut comparator anywhere in it.
- **The sawtooth search is a factor-location method.** Its whole content is: make the
  `hilo(N,R)` cut decision cheap (FORMULAS §7; `frontier_sieve.py`). Our own proven
  barriers (`sieve-barriers`, the `N^{1/5}` actual-row theorem; the candidate-location
  wall) show the atlas's location machinery is exponentially walled for balanced `N`.
  Composing an exponentially-walled locator with NFS does not produce a sub-`L[1/3]`
  method; you would just be paying NFS cost plus a worse locator.
- **Where they *touch*, the touching point is ECM, which the atlas does not improve.**
  The only atlas-adjacent object NFS uses is ECM (cofactorization, §1). The atlas does
  not make ECM faster, so there is no transfer. The prime-recurrence identities
  (FORMULAS §1,§6: tooth addresses `T_j=j(j+1)/2`, cumulative inverse jumps `J(H)`)
  are exact ways to read `p+q` or an index from `N` in `O(√N)` or worse — exponential,
  and orthogonal to NFS's relation machinery; they feed the sawtooth comparator, not a
  sieve over number fields.

The honest residual: the atlas could in principle supply a *special form* that routes
`N` to the faster SNFS — but a random RSA modulus has no such form (§3), so this never
fires for the targets we care about. For structured or partially-known keys it could
matter, which is the partial-information lane (`coppersmith.py`, §18/§12 of FORMULAS),
not a general NFS speedup.

---

## 5. 2023–2026, and the reality check

- **Umans–Wang 2025** (arXiv:2511.10851): a number-theoretic conjecture that, if true,
  would lower the *deterministic, rigorous, exponential-time* factoring exponent from
  `N^{1/5}` (Harvey 2021) to `N^{1/6}`. This is **not** a GNFS improvement and **not**
  sub-exponential — it lives in the rigorous track, which is exponential and far slower
  than GNFS in practice.
- **He–Sahai 2026** (arXiv:2608.06681): *partially refutes* it — kills the
  arithmetic-progression (rank-1) construction in the useful regime `(α,β)=(1/3,1/3)`;
  the higher-rank conjecture stays open. So even the conditional `1/6` is not secured.
- **Records** (engineering, no new algorithm): RSA-250 (829-bit) in 2020 at ~2700 CPU
  core-years with CADO-NFS; 2026 GPU ports of CADO reached RSA-260 (862-bit) and
  RSA-896 (896-bit) — both authors state *no algorithmic improvement*, just GPU scale.
  Extrapolation: RSA-1024 ≈ \$30M/number; **RSA-2048 is far beyond any known classical
  method** (no proof rules out a faster one).

---

## Bottom line

Combine ECM with NFS (pretest + internal cofactorization) and, across a bank of
same-size challenges, consider the batch/factory amortization — both are real and
both are in `nfs_pipeline.py` / documented. Use MNFS for a ~1% constant if ever
implementing GNFS. Do **not** expect SNFS (RSA has no special form), TNFS (DLP-only),
or any sawtooth/prime-recurrence hybrid to lower the `L[1/3,1.923]` wall — the repo's
own barriers and the literature agree it has stood since 1993. The honest path to more
bits here is engineering the known engines (SIQS → block-Lanczos → native/GPU ECM →
CADO-NFS), not a new algorithm; the honest path *past* NFS is quantum (Shor), which is
outside this classical collection.

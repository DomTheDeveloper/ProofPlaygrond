# Higher-bits roadmap: what raises the practical factoring ceiling, and its status

"Higher bits" splits into two things that must not be conflated:

- **More total bits, balanced** (the RSA-challenge sense): only the known
  sub-exponential engines move this. The atlas sieve theory is *proven* walled
  (`sieve-barriers`: the `N^{1/5}` actual-row theorem; even a best-case `N^{1/6}` is
  `2^{b/6}`, exponential). So gains here are **engineering**, not new mathematics.
- **More bits of reach against structured/unbalanced keys** (one smallish factor,
  small `p±q`, smooth `p±1`, a known prefix): ECM-at-scale + the atlas's exact
  special-case catchers + Coppersmith extend this, still exponential for balanced `N`.

This file tracks the engineering ladder. Reality anchor (see NFS-COMBINATIONS.md):
balanced records went 795→829 (2020)→862→896 bits (2026) on GPU scale alone, no new
algorithm; RSA-1024 ≈ \$30M/number; RSA-2048 far beyond any known classical method
(not proven impossible — see SUB-L13-FRONTIER.md).

## Measured ceiling on this host (pure Python unless noted)

| Engine | Practical ceiling (balanced) | Notes |
| --- | --- | --- |
| trial / Fermat / p-1 / p+1 | structure-bound | tiny factor, small gap, smooth p±1 |
| Pollard rho (Brent) | ~80–90-bit N | cost set by smallest factor |
| SQUFOF | ~88-bit | band-gated |
| ECM (pure Python) | ~40–44-bit *factor* | cost set by factor size, not N |
| ECM (C/GMP) | 128-bit via ECM, ~3 s | 57 curves/s, 3.6× Python |
| single-poly QS | ~128-bit | |
| MPQS | ~140-bit (~49 s) | |
| **SIQS + large primes** | **~160-bit** (140b 32s, 150b 110s) | `siqs.py`; the current top pure-Python engine |
| GNFS | — (not implemented) | the only route to balanced RSA sizes |

## The five builds, by impact per effort

**#1 Large primes (single) — DONE.** A sieve survivor with one leftover prime
`≤ B²` is kept and paired; ~2× relation yield. Present in `siqs.py` (both the
dispatcher engine and the verified direct-recompute variant). Next increment:
**double large primes** (+10–20 digits) via a prime-cofactor graph with cycle
detection.

**#3 SIQS (self-initialization) — DONE.** One hard `A` serves `2^{k-1}` polynomials
so `inv(A,p)` is amortized; wired into `strategies.factor` as the top rung. Pushed
the ceiling ~140→~160 bits. *Known correctness bug to fix:* the Gray-code variant on
`main` returns no split on some mildly-**unbalanced** semiprimes (reproducer:
`N = 1079169055687 · 48749104979`, 36/40-bit — MPQS and the direct-recompute SIQS
both factor it). The inverse-amortized direct-recompute self-init does not have this
bug and is the drop-in fix.

**#2 Linear algebra — filtering now; block-Lanczos at NFS scale.** Honest finding:
at the factor-base sizes pure-Python SIQS can sieve (a few thousand primes), the
bit-packed dense GF(2) elimination is **not** the bottleneck — sieving dominates — so
a pure-Python Montgomery block-Lanczos buys little here. The practical LA win at this
scale is **singleton filtering** (drop relations that uniquely own a prime; iterate),
the same preprocessing NFS does. Block-Lanczos / block-Wiedemann is essential only at
NFS scale (millions of columns) and belongs to the native/CADO path, where CADO
already provides it.

**#4 Native + parallel + FFT ECM — partially present.** `c/` already has a single-
threaded GMP ECM (57 curves/s, 3.6× Python). The wins left: **OpenMP over the curve
loop** (~4× on this 4-core host), **PRAC addition chains** (~10–20% per curve), and an
**FFT / Brent–Suyama stage 2** (large stage-2 reach). Unlocks ~50–60-digit factors and
native-speed pretesting. Medium effort, good scaffolding in `c/factor.c`.

**#5 GNFS via CADO-NFS — orchestration only.** The only route to balanced RSA sizes
(RSA-100…RSA-250 ≈ 330–829 bits). Not implemented here and CADO is not installed in
this container; `nfs_pipeline.cado_nfs_plan` gives the exact command + cost anchor,
and `factor_pipeline` does the ECM pretest so NFS would see only a hard cofactor. The
real combination work (ECM pretest + internal ECM cofactorization + batch/factory
amortization across the `codes/` bank) is in NFS-COMBINATIONS.md and `nfs_pipeline.py`.

## Honest ordering

Fastest measurable wins first: **double large primes** (extends `siqs.py` a further
10–20 digits) and **OpenMP ECM** (~4× pretest throughput), both buildable here.
**SIQS → block-Lanczos → native/GPU ECM → CADO-NFS** is the real scaling path, but its
far end is an external-binary + GPU engineering effort, not a pure-Python addition, and
none of it threatens a balanced RSA-2048. The honest path *past* `L[1/3]` is quantum
(Shor), outside this classical collection.

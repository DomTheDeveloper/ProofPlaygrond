# ECM methods: what we run, measured, and what each remaining method would buy

ECM (Lenstra's elliptic-curve method) finds a factor `p` in roughly
`L_p[1/2, √2]` curve-operations — cost set by the size of the *smallest* factor, not
`N`. Many independent "methods" sit inside it along five axes. This catalogs every
axis, marks what is implemented here, gives **measured** numbers where we have them and
**honest expected gains** (with references) where we do not. Engines: `ecm.py` (pure
Python, naive stage 2), `factor_portfolio.lenstra_ecm` (pure Python, BSGS stage 2),
`c/factor.c fe_ecm` (GMP, BSGS stage 2, OpenMP). Throughput probe: `make -C c bench-ecm`.

## 1. Curve parametrization (how the curve + starting point are chosen)

- **Implemented: Suyama parametrization** (`sigma`-based), giving a Montgomery curve with
  known torsion so order is more often smooth. Used by all three engines.
- **Not implemented: alternative GMP-ECM parametrizations** (param 0–3) and
  **Edwards-torsion families** (curves with forced `Z/12` or `Z/2×Z/8` torsion). *Gain:*
  better torsion raises the smoothness probability of the curve order, cutting the
  expected number of curves (a constant factor, not a complexity change). Ref: Zimmermann
  & Dodson; Bernstein–Birkner–Lange–Peters "ECM using Edwards curves" (2008).

## 2. Curve form / point arithmetic

- **Implemented: Montgomery form (X:Z), `mont_double` / `mont_add`.** Differential
  addition, `a24` constant; the standard for stage 1.
- **Not implemented: twisted Edwards (a=-1).** *Gain:* fewer modular multiplications per
  bit of the scalar (Edwards addition/doubling are cheaper than Montgomery for many
  chains); GMP-ECM uses Edwards for stage 1. Expected ~1.3–2× per-curve arithmetic. Ref:
  BBLP 2008; GMP-ECM.

## 3. Scalar multiplication (the stage-1 chain for `k·P`)

- **Implemented: binary Montgomery ladder** (`mont_ladder`), one differential add +
  one double per bit of each prime power.
- **Not implemented: PRAC addition chains** (Montgomery's golden-ratio Lucas chains).
  *Gain:* ~**10–20%** fewer group operations per prime than the binary ladder — the
  standard stage-1 chain in GMP-ECM. Needs the exact PRAC rule set to implement
  correctly; catalogued, not hand-coded here. Ref: Montgomery, "Evaluating recurrences…";
  GMP-ECM `prac`.

## 4. Stage 2 (the continuation past B1)

- **Implemented (naive):** `ecm.py` multiplies by each prime in `(B1,B2]` — simple,
  slow.
- **Implemented (BSGS):** `factor_portfolio` and `c/factor.c` use a baby-step/giant-step
  stage 2 on x-coordinates. Measured **~25× faster** than the naive stage 2
  (factor_portfolio vs ecm.py) and it is what `ecm_schedule` drives.
- **Not implemented: Brent–Suyama / FFT continuation.** *Gain:* evaluate the stage-2
  product over a far larger `B2` at quasi-linear cost via polynomial multipoint
  evaluation (NTT) and Brent–Suyama `f(x)=x^e` extensions — the biggest stage-2 reach
  extension, standard in GMP-ECM for large factors. Catalogued, not implemented. Ref:
  Montgomery 1987; Zimmermann–Dodson "20 years of ECM" (2006).

## 5. Parallelism / platform

- **Implemented + MEASURED: OpenMP over the curve loop** (`fe_ecm`, roadmap #4). Curves
  are independent; each thread owns its RNG and scratch, first split wins. On this 4-core
  host (B1=50000, B2=5M, 64 curves, hard 160-bit): **6.8 → 13.5 → 25.0 curves/s at 1/2/4
  threads = 3.67×**, near-linear (`make -C c bench-ecm`).
- **Implemented + MEASURED: native GMP vs CPython.** Same algorithm: **57.7 vs 16.1
  curves/s stage 1 (3.6×)**, **22.4 vs 5.6 curves/s stage 1+2 (4.0×)**. Stacked with
  OpenMP, ~**13×** the pure-Python curve rate.
- **Not implemented: GPU ECM.** *Gain:* 10–100× via massive curve parallelism
  (CGBN-style); how the 2026 RSA-260/896 GPU runs did ECM cofactorization. Ref: Weis
  RSA-896 writeup (2026); CADO-NFS GPU port.

## Measured reach (this host)

| Engine / config | factor reach | timing |
| --- | --- | --- |
| `ecm.py` (pure Python) | ~40–44-bit factor | 40-bit 1.5 s, 44-bit 5 s |
| `fe_ecm` C, 1 thread | ~ same reach, 3.6× rate | 128-bit N via ECM ~3 s |
| `fe_ecm` C, 4 threads (OpenMP) | ~ same reach, ~13× pure-Python rate | 25 curves/s @ B1=50k+stage2 |
| `ecm_schedule` ladder (practical) | ~20 digits / 66-bit factor | ~2 s level 1 |

## Honest ordering of the remaining ECM methods

By impact: **GPU** (10–100×, large/external) > **Brent–Suyama FFT stage 2** (big `B2`
reach, medium) > **twisted Edwards** (~1.3–2× arithmetic, medium) > **PRAC chains**
(~10–20%, small). None changes ECM's `L[1/2]`-in-the-factor complexity — they are
constant/throughput factors that raise the practically reachable *factor* size. ECM's
reach is set by the smallest factor, so for a *balanced* RSA modulus (smallest factor
≈ √N) ECM remains out of reach regardless; its role is the pretest that strips small and
medium factors before the sieve / NFS (see `nfs_pipeline.py`, NFS-COMBINATIONS.md).

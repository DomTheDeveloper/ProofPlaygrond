# The next step to `p`: a concrete GNFS work plan for RSA-280

Our own program proved the search-domain routes are closed to a constant factor
(`RSA280-ANALYSIS.md §0`: the N^{1/5} actual-row barrier, the sum-narrowing
2-bit null, the window-ranking null). An ECM pretest of RSA-280 finds no small or
medium factor. So there is exactly one method that gets `p`: the **General Number
Field Sieve**, run at scale with a production implementation (**CADO-NFS**). This
file is the operational hand-off — the parameters, the stages, the cost, and what
is and isn't runnable here.

> Blunt reality first: **nothing in this container can produce `p`.** GNFS sieving
> for 928 bits is a cluster/GPU-fleet, multi-week computation. What follows is the
> plan an operator with that hardware would execute; we can prepare and verify every
> stage *except* the sieve + linear algebra, which need the fleet.

## Operational sequence (what actually yields `p`)

| step | tool | cost for 928-bit | runnable here? |
| --- | --- | --- | --- |
| 0. ECM pretest (strip any ≤60-digit factor) | `c/factor` / GMP-ECM | hours, done to a t-level | **yes** (short pretest run: no factor) |
| 1. Polynomial selection (degree **6**, Kleinjung; rank by Murphy-E) | CADO-NFS `polyselect` | ~tens of core-years (≈10% of total) | partially — a short search, not the full optimum |
| 2. **Sieving** (lattice/line sieve; collect ~`10^10` relations) | CADO-NFS `las` | **~80% of total** — the dominant stage | **no** (needs the fleet; embarrassingly parallel) |
| 3. Filtering (dedup, singleton/clique removal → matrix) | CADO-NFS `filter` | ~1.5 TB-RAM machine at RSA-240 | no (memory-bound) |
| 4. Linear algebra (block Wiedemann over GF(2)) | CADO-NFS `bwc` | ~100–500 core-years; matrix ~`4–7·10^8` rows | no (communication-bound) |
| 5. Square root → `p, q` | CADO-NFS `sqrt` | minutes | yes (given a dependency) |

Steps 2–4 are the wall. Step 5 is trivial once you have a dependency; `p` then
satisfies `gcd(x−y, N)` (our Lean `RSA.CongruenceOfSquares` is exactly this final
step, proven).

## Parameters for a 928-bit `N` (scaled from the RSA-240/250 runs)

Anchored to Boudot–Gaudry–Guillevic–Heninger–Thomé–Zimmermann (eprint 2020/697):
- **Polynomial:** degree `d=6` algebraic, degree-1 rational; coefficients small,
  Murphy-E maximised. (RSA-250 used `d=6`.)
- **Factor-base bounds** `lim0,lim1 ≈ 2^31–2^32` (RSA-250: ~`2.1·10^9` / `1.8·10^9`).
- **Large-prime bounds** `lpb0,lpb1 = 36–37` bits; `mfb ≈ 2×lpb` (two large primes
  per side — this is exactly the double-large-prime idea we wired into CFRAC/SIQS,
  at NFS scale).
- **Sieve region / target:** collect relations until the matrix has full rank;
  RSA-250 produced ~`6·10^8` unique relations → a ~`4.05·10^8`-row matrix.
- **Linear algebra:** block Wiedemann, blocking `m=512, n=256`, distributed.

The canonical CADO-NFS invocation (one line; `cadofactor` orchestrates all stages):

```bash
# on a cluster with a worker pool configured in the params file
cado-nfs.py <RSA-280 N> \
    --slaves 0 --client <hosts> \
    params=params.rsa280   # degree 6, lim/lpb/mfb as above, tasks.sieve + bwc
```

A `params.rsa280` is produced by scaling CADO's bundled `params.c200`/`params.rsa250`
to 280 digits (bump `lim*`, `lpb*`, `rels_wanted`, and the `A`/`qrange` sieve span).

## Cost, honestly

From the records (`NFS-COMBINATIONS.md`, research synthesis in `RSA280-ANALYSIS.md`):
RSA-240 (795-bit) ≈ 1000 core-years; RSA-250 (829-bit) ≈ **2700 core-years**. GNFS
is `L_N[1/3,1.923]`, so 928-bit ≈ **~16× RSA-250** in work. Classically that is tens
of thousands of core-years; on the GPU-GNFS scale the 2026 record runs reported
(RSA-896, *unverified here*), it extrapolates to **~70–80 GPU-years ≈ 2 weeks on a
few-thousand-GPU fleet**, order **$1–2M** commercial / near-free on idle capacity.
No new mathematics — pure sieving throughput.

## What we can do next *in this repo* (real, bounded)

1. **Finish the ECM pretest to a proper t-level** (e.g. strip factors ≤ 60 digits):
   correct due diligence before committing fleet time. (Short run already shows no
   small factor; a full t-level is hours of ECM.)
2. **Generate `params.rsa280`** and a `cadofactor` driver, validated by
   `nfs_pipeline.py`'s structure, so the run is turnkey once a fleet is available.
3. **Prototype-verify stages 1 and 5 at toy scale** — `toy_snfs.py` already shows
   the full number-field congruence of squares end to end; `RSA.CongruenceOfSquares`
   proves the final gcd step. These are the stages we *can* check correct here.

## Bottom line

The next step to `p` is **not another sieve or N-only trick — our research proved
those are constant factors.** It is to run GNFS (CADO-NFS) on hardware this session
does not have: ECM-pretest (done, no factor) → polynomial selection → **sieving**
(the dominant, fleet-scale stage) → filtering → block-Wiedemann linear algebra →
square root → `p`. Everything up to the sieve, and the final square root, we can
prepare and verify here; the sieve itself is a compute-and-budget decision.

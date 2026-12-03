# Verified 120-bit N-only semiprime recovery — bounded replication

**By Dom the Developer** · 2026-12-02 (Pacific time)

**Status:** Verified computational benchmark using a **standard single-polynomial quadratic sieve (QS)**. **Not a new algorithm or factoring-complexity result.** Does not factor RSA-280.

## Exact 120-bit factorization

```text
N = 1176867631818013292843077762515168571
p = 1063490673864639899
q = 1106608323645538529
N = p * q
```

Here `N.bit_length() == 120` and both factors have 60 bits. The factoring function receives only `N`, not `p`, `q`, or factor-derived hints. The two factors are independently certified prime (deterministic Miller-Rabin bases for 64-bit integers), with exact division in both directions and exact multiplication.

## Six predeclared exact-width holdouts

All six independently generated products have **exactly 120 bits**. For each, choose two distinct 60-bit primes in `[3*2**58, 2**60)`, using Python PRNG seed `202612030812`. All cases, including failed searches, appear in `results.json`.

| Case | Factored? | Wall time (s) | Smooth relations | Dependencies | Scored positions |
|---:|:---:|---:|---:|---:|---:|
| 0 | No | 5.083 | 1068 | 0 | 19,660,800 |
| 1 | No | 5.377 | 1454 | 0 | 19,660,800 |
| 2 | No | 5.011 | 835 | 0 | 19,660,800 |
| 3 | No | 5.060 | 1003 | 0 | 19,660,800 |
| 4 | **Yes** | **4.713** | **1683** | **2** | **17,760,256** |
| 5 | No | 4.950 | 842 | 0 | 19,660,800 |

Fixed QS budget for all inputs: factor-base bound `B=35000`, at most `1200` blocks of `16384` positions, `max_power=262144`, `log_slack=9`, at most `3300` smooth relations. Successful case: 1,881 factor-base primes, 3,917 root progressions, 1,723 score candidates and exact smoothness tests. Sieve-time 4.522 s, setup 0.036 s, exact trial 0.135 s, parity elimination and recovery 0.014 s; total 4.713 s local wall time. Peak process RSS was 132,004 KiB including interpreter, NumPy and SymPy. Times vary by machine, and these are single-run timings.

**Important precision correction:** the successful member of an *earlier* nominal-120-bit cohort was **119 bits**, while the exactly 120-bit member failed. This new cohort is an independent exact-width experiment, with **1/6 success**, not 6/6 and not a 100%-reliable factorizer. An older 128-bit control also failed: 40,960,000 scored positions, 2,498 smooth relations against 4,740 factor-base primes, zero dependencies under its cap. That observation does not establish an asymptotic lower bound.

## Reproduce and audit

Requirements: Python 3, NumPy and SymPy. Run from this directory:

```sh
python replay.py reproduced.json
python verify.py reproduced.json
python verify.py results.json
python -c 'from factor_pair import getPair; print(getPair(77))'  # (11, 7)
```

`replay.py` reproduces the same seeded inputs and public solver parameters and logs every outcome. `factor_pair.py` contains the bounded N-only solver. `verify.py` is an independent arithmetic verifier that does **not** import the factoring code or control-generation helper. Check `SHA256SUMS` for exact publication payload hashes. The release is also available as `paper.tex` and a separately rendered `paper.pdf` artifact.

## How to scale responsibly

The present setup is *single-polynomial* QS with exact factor-base smoothness checks and inline GF(2) elimination. For larger controls, implement **SIQS** (many small-valued sieving polynomials), **single/double-large-prime partial relations**, relation-cycle matching and deduplication, then sparse Block Lanczos/Wiedemann. Report independent **useful dependencies per construction-inclusive CPU second**, not only a reduction in modular-mask or square-root calls.

For RSA-280 (928 bits, 280 decimal digits), compare against **GNFS**, not this prototype QS: polynomial selection, two-sided lattice sieve, partial-relation filtering, sparse linear algebra, and square-root phase. The local proof obligations for adding cavity/sawtooth accelerators are relation coverage, nontrivial dependency generation, full construction and memory accounting, and final exact factor recovery. No 928-bit factor or polynomial-time factoring guarantee is claimed.

### References

- [FLINT's quadratic-sieve explanation](https://flintlib.org/doc/algorithms/number-theory/quadratic-sieve.html)
- [Official CADO-NFS documentation](https://cado-nfs.gitlabpages.inria.fr/)
- [SIQS implementation and pipeline explanation](https://siqs.net/how-it-works.html)

No paid compute was used. Publication is a **measured reproduction of established methods**, not a claim of cryptanalytic novelty.

# Native-code factoring kernels (C)

A C port of the atlas factoring engine for word-size inputs (`N < 2^63`), where
leaving Python is worth the most. The hot `O(N^1/4)` loops — Pollard rho (Brent)
and SQUFOF — are in native 64-bit arithmetic with **Montgomery multiplication**;
the full word-size dispatcher mirrors the Python ladder: trial division,
deterministic 64-bit Miller–Rabin, Fermat (with a mod-64 square screen), Pollard
`p-1` (Montgomery), SQUFOF, Williams `p+1` (Lucas `V`-sequence), Hart's one-line,
and Lehman, then a recursive split of each cofactor. Out-of-range `N ≥ 2^63` are
reported, not silently truncated.

```
make                       # build (cc -O2 ... -lm)
./atlasfactor 10142789312725007          # 100711409 * 100711423
./atlasfactor --challenges ../challenges.txt   # factors the word-size subset
./atlasfactor --bench --samples 200      # rho vs SQUFOF kernel timings
```

## Why C, and is anything faster?

Measured here (identical balanced semiprimes, full factorization):

| factor bits | Python `factor()` | C `atlasfactor` | speedup |
| ----------: | ----------------: | --------------: | ------: |
|          32 |          1.5 ms   |        0.17 ms  |   ~9×  |
|          48 |          3.2 ms   |        0.28 ms  |  ~11×  |
|          62 |         16.8 ms   |        0.65 ms  |  ~26×  |

Pure kernel times (`--bench`) are 4–770 µs. The headline finding:

* **C vs Go:** both are within ~1.5–3× of each other; essentially all of the win
  over Python is *leaving the interpreter*, not the specific compiled language.
* **Faster than naive C?** Yes, but via technique, not language: **Montgomery
  reduction** replaces the division in `a·b mod n` with a multiply and a shift,
  which is why the rho inner loop here beats a `%`-based C loop. The next lever is
  **better algorithms** (ECM, SIQS), not instruction tuning.
* **Raw assembly?** Not necessary. For the bignum range this tool deliberately
  excludes, **GMP already ships hand-tuned per-CPU assembly** (its `mpn` layer),
  so "C + GMP" *is* the assembly route — hand-writing it buys a small constant
  factor at a large maintenance cost. For the word-size range here, Montgomery-in-C
  is at the practical ceiling.

## Scope and correctness

`N < 2^63` only. Larger atlas challenges (balanced 128–256 bit, which the Python
Fermat sieve splits in one step) need a bignum build and are reported as
*skipped*. Every factor is verified by exact division; `full_factor` cross-checks
3/3 hundred random word-size semiprimes against the Python `strategies.factor`
reference (see the project's check script). SQUFOF uses the same multiplier race
and even-index square-form rule as the Python/reference implementation, with
`__int128` for the `k·N` discriminant.

`benchmark.txt` is a recorded run with host and toolchain noted.

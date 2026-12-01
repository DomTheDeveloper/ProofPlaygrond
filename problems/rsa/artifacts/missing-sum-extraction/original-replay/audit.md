# Uploaded missing-sum experiments: independent replay

All six original programs completed with exit status 0 and empty stderr. The
original files were not edited; their SHA-256 hashes were checked again after
execution. Full stdout, per-child resource metrics, source hashes, environment,
commands, and timestamps are retained alongside this note. `runner.py` repeats
the six original runs and an explicitly separate deterministic `verify.py` run
with seed 0.

## Observed runs

| Original program | Wall seconds | User + system CPU seconds | Peak RSS, KiB | Observed result |
|---|---:|---:|---:|---|
| verify.py | 0.703 | 0.683 | 45,212 | All five printed identity/coverage flags true; 10403 = 103 × 101 |
| extract.py | 1.107 | 1.797 | 75,456 | All 11 generated inputs factored; one final square test for every input |
| wall.py | 0.554 | 1.370 | 54,536 | Reproduced finite-size fit 0.410 × bits − 3.2 |
| cov.py | 10.951 | 11.690 | 125,948 | All 210 true sums survived; maximum position among survivors was 2 |
| mitm2.py | 0.505 | 0.464 | 44,600 | All 3 generated inputs factored |
| ceil2.py | 0.051 | 0.021 | 16,252 | Printed the supplied formulas; it performs no factoring benchmark |

The separate seed-0 verification run took 0.703 seconds, used 45,076 KiB peak
RSS, and produced the same text as the unseeded original run. Equality of text
does not mean the sampled inputs were identical.

Timing includes Python and dependency startup. Per-child CPU and RSS came from
`os.wait4`; wall timing polls completion every 0.05 seconds, which is particularly
coarse for `ceil2.py`. This was a shared container without CPU pinning. Hardware
reported Intel Xeon Platinum 8573C and 9 visible logical CPUs; Python 3.12.14,
NumPy 2.3.5, SymPy 1.14.0. CPU time can exceed wall time because dependencies may
start worker threads. These whole-script timings do not compare algorithm-only
performance.

## What the original outputs establish

- The seven balanced extraction cases were actually 22, 27, 30, 35, 38, 42,
  and 47 bits. All seven full-interval filters left one candidate. On the largest
  input the sieve visited an interval of 1,194,833 integers before one exact
  square test; plain Fermat performed 113,676 square tests before success.
- The four close extraction cases were actually 22, 30, 38, and 46 bits. Plain
  Fermat needed one square test on each, whereas the sieve still materialized
  and filtered its entire interval.
- Coverage labels 36, 44, and 50 bits are requested generator settings, not
  actual product sizes. Actual distributions were 51 at 34 bits plus 69 at 35;
  24 at 42 plus 36 at 43; and 17 at 48 plus 13 at 49, respectively. All 210
  sums survived. The first two groups had position 1 throughout; the last had
  minimum/median/maximum positions 1/1/2.
- MITM outputs were 11251 × 6389 (27 bits), 129313 × 112207 (34 bits), and
  2970467 × 1703941 (43 bits), although printed nominal labels were 28, 36,
  and 44. Reported maximum single-table entry counts were 729, 2160, and 486.
- `wall.py` measures local-set cardinalities and constructs no large CRT
  tables. Its 2048-bit row is an extrapolation from eight inputs of actual
  size 31 through 255 bits. `ceil2.py` is entirely a formula table.

`seeded_corpora.json` records exact N,p,q values from a separate replay of the
unchanged seeded generators; `actual_bit_sizes.json` records grouped sizes.
Those generator-only replays exclude all algorithm runs and preserve the
original generator call order.

## Corrections required before citing the headline

1. **The sieve is not segmented.** `np.arange(L,U+1)` and full-interval masks
   allocate Θ(W) space. All filters operate across the full interval, even when
   the answer lies at its beginning. A genuine segment implementation would
   have an explicit bounded segment width and iterate over segments.
2. **One final square test does not mean constant work.** For k filter primes,
   the original vector code applies k filters to W entries, plus setup and
   the surviving exact tests. Filtering cost is omitted by the displayed
   `exact tests` count.
3. **MITM memory is not MITM runtime.** The code scans arithmetic progressions
   for every left residue and probes a right-residue hash set. Its full scan
   visits at most |R_A|(ceil(W/M_A)+1) progression candidates, in addition to
   building both tables and testing accepted candidates. It does not execute
   only sqrt(|R_M|) work. Peak single-table length also omits the other table,
   its hash-set copy, integer storage, and transient CRT construction lists.
4. **0.410 and 0.205 are finite-size fit coefficients.** They are not proven
   asymptotic exponents or lower bounds on other attacks. For consecutive
   primes through y, log M = Θ(y), k = Θ(y/log y), and
   log2 |R_M| = log2 M − k + O(log log y). At the point M first exceeds a
   balanced interval width W = Θ(sqrt(N)), this is b/2 − O(b/log b), up to
   prime-overshoot and lower-order terms. The coefficient therefore approaches
   1/2 rather than staying 0.410.
5. **Expected survivors are not certified interval counts.** W|R_M|/M is the
   exact mean over uniformly translated intervals modulo M. It need not equal
   the count in the particular interval derived from N. `wall.py` does not
   enumerate that interval to verify its estimate.
6. **The GNFS column is a leading-term heuristic expression.** Substituting b
   into exp((64/9)^(1/3)(log N)^(1/3)(log log N)^(2/3)) is not a measured
   operation count or a hardware runtime estimate. `2^117` is only the
   displayed leading-term value at b=2048.
7. **The generator does not enforce its requested bit length.** Its even-b
   balanced products are one or two bits below b in these samples; the close
   products are two bits below. The generator uses floating-point constants
   in interval endpoints, which would also be unsuitable for truly arbitrary
   sizes without replacing them by exact rational integer arithmetic.
8. **Verification is not fully seeded.** `verify.py` uses the process default
   random state. Its sampled loops skip equal primes, so the number of
   successful comparisons is smaller than the nominal loop counts and is
   not printed. The deterministic wrapper is clearly labeled separately.
9. **One worked-example lower endpoint is rounded downward.** `verify.py`
   prints [203,216] for N=10403; the certified sum interval begins at 204.
   The mod-4 filter removes 203, so this does not change its factor result.
10. **Large RSA inputs are not supported by these arrays as written.** The
    NumPy coordinate array uses signed 64-bit integers. A full-size N needs
    arbitrary-precision centers with bounded local offsets, in addition to
    segmentation and explicit computational budgets.

## Why the algebraic checks are valid

Write p−1=ga and q−1=gb with gcd(a,b)=1. Then lambda(N)=gab and
N−1=g(gab+a+b). Since gcd(a+b,ab)=1,
gcd(N−1,lambda(N))=g, hence phi(N)=lambda(N)g. Expanding
(p−1)(q−1) gives p+q=N+1−phi(N). This is an exact reduction when lambda(N)
is available; the code obtains lambda from the known validation factors.

For an odd prime ell not dividing N, the allowed-sum set is the image of
a ↦ a+N/a on the nonzero residues. The involution a ↦ N/a has 1+chi_ell(N)
fixed points. Its orbit count is (ell−1+1+chi_ell(N))/2, proving the cardinality
(ell+chi_ell(N))/2. The actual factor residues yield the actual sum, so it
always survives. The discriminant identity (p+q)^2−4pq=(p−q)^2 gives the
equivalent square test. These arguments do not show that all local survivors
are globally valid sums or give a fast way to select the true one.

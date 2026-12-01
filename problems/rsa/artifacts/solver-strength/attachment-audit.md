# Audit of the supplied missing-sum experiments

Scope: the seven original files in `missing_sum_experiments(1).zip`. The companion
[attachment-audit.json](attachment-audit.json) records the exact archive and file SHA-256 hashes, environment,
complete rerun output, measured elapsed times, and deterministic generated examples.
The original archive is preserved as [missing-sum-upload.zip](missing-sum-upload.zip). Its scripts are historical experiment inputs; their unsupported complexity claims are corrected below. The integrated solver uses the corrected bounded implementations linked from the [solver documentation](../../code/atlas-maps/README.md).

## Verified mathematics

For distinct primes `p,q`, `N=pq`, `s=p+q`, and `lambda=lcm(p-1,q-1)`:

- `phi(N) = lambda * gcd(N-1,lambda)` and `s=N+1-phi(N)`.
- The candidate `s` factors `N` when `D=s*s-4*N` is a nonnegative square and
  `(s±sqrt(D))/2` are nontrivial integer factors whose product is `N`.
- For odd primes `p,q`, `s == N+1 (mod 4)`.
- If `N == 2 (mod 3)`, then `s == 0 (mod 3)`.
- For an odd prime `ell` not dividing `N`, let `R_ell` contain the residues `s`
  for which `s*s-4*N` is a square or zero modulo `ell`. Then
  `|R_ell|=(ell+Legendre(N,ell))/2`, and the true sum always survives.
- The interval `ceil(sqrt(4N)) <= s <= floor(sqrt(9N/2))` contains the sum if
  `q<=p<=2q`. This balance condition is an assumption about the input family.

For the first identity, write `p-1=g*a` and `q-1=g*b` with `gcd(a,b)=1`. Then
`lambda=g*a*b` and `N-1=g*(g*a*b+a+b)`, so
`gcd(N-1,lambda)=g*gcd(a+b,a*b)=g`.

For the residue cardinality, `(s-y)(s+y)=4N` has `ell-1` ordered solutions over
the field. The number of solutions with `y=0` is `1+Legendre(N,ell)`; counting
the two signs of every other square root gives the stated formula.

## Reproduction results

All original scripts completed successfully within the 45-second per-script bound.
The exact output and elapsed wall times are in the JSON.

- `verify.py`: all reported identities passed the sampled checks.
- `extract.py`: all seven balanced examples factored, with actual product sizes
  22, 27, 30, 35, 38, 42, and 47 bits; all four close-prime examples factored.
- `cov.py`: true sums survived in 120/120 nominal 36-bit trials, 60/60 nominal
  44-bit trials, and 30/30 nominal 50-bit trials.
- `mitm2.py`: all three nominal 28-, 36-, and 44-bit examples factored.

These checks support correctness for the tested cases. They do not show practical
factoring of RSA-sized unstructured semiprimes.

## Corrections needed before integration

1. The advertised segmented sieve is a full-interval allocation. `extract.py`
   creates `np.arange(L,U+1,dtype=np.int64)` and computes every filter over that
   entire array. Time is proportional to the interval size times the number of
   filters; memory is proportional to the interval size. Large integer endpoints
   and practical allocation limits prevent RSA-size use.
2. A very small exact-square-test count does not measure total extraction work.
   Array construction, table building, modular arithmetic, filtering, and
   allocation dominate some examples. Seven-repeat comparisons against the
   included Fermat baseline are recorded in the JSON, including close factors
   for which the sieve performs substantial work before an immediate Fermat hit.
3. The claimed `2^(0.41b)` CRT class cost is an empirical linear extrapolation,
   not a fixed asymptotic exponent. With the first odd primes and `M` just above
   `W=Theta(sqrt(N))`, prime number estimates give
   `log2 |R_M| = b/2 - Theta(b/log b)`.
4. The claimed `2^(0.205b)` meet-in-the-middle time is not established by the
   implemented algorithm. It builds two half tables, then for each residue in
   `A` scans all representatives in the interval with spacing `M_A`. Before
   early success, the number of these progression candidates can be as large as
   `|A|*(ceil(W/M_A)+1)`. Table size is not join time. For roughly balanced
   modulus and count halves, this is approximately `sqrt(W*|R_M|)` when `M≈W`,
   rather than `sqrt(|R_M|)`. A join that enumerates all survivors must also pay
   its output cost.
5. A direct local residue count for a deterministic, generated 2047-bit balanced
   semiprime used 131 odd primes through 743 to exceed the interval width.
   It gives `log2(W)=1020.275`, `log2(M)=1027.014`, and
   `log2(|R_M|)=895.627`. Computing these counts is cheap; constructing those
   classes is not. The original fit predicts about `2^836` classes at 2048 bits.
6. `ceil2.py` prints hard-coded extrapolations and a leading GNFS L-notation
   expression. Those figures are estimates, not measured runtimes, calibrated
   operation counts, or established security-bit assessments.
7. `verify.py` has no random seed despite the README's fixed-seed claim.
   The generators' nominal bit sizes also differ from actual `N.bit_length()`.

## Integration recommendation

Use the residue conditions as a bounded optional search stage after a cheap
Fermat prefix. Preserve exact factor multiplication checks on every successful
exit. Represent candidates as `large_Python_integer_start + 4*small_offset`;
segment and shrink the offset array after each filter. This avoids int64
endpoints and keeps the work and memory within declared budgets. Cache reusable
quadratic-residue tables, account separately for per-N masks, and report counts
of scanned offsets, modular checks, surviving candidates, and square tests.

Leave the ZIP's extrapolated ceilings out of capability claims. Compare methods
using the same public input, declared budget, actual product bit length, and
elapsed runtime, with known factor pairs used only for validation. The current
repository must be assessed separately because this audit covers only the ZIP.

## Reproduction

The unchanged original archive is preserved above. From the repository root,
with NumPy and SymPy installed, rerun its scripts and the audit measurements:

```sh
python3 problems/rsa/code/atlas-maps/audit_missing_sum_upload.py \
  --output /tmp/missing-sum-upload-audit.json
```

Each original script has a 45-second subprocess ceiling. The original
`verify.py` is intentionally left unseeded, matching the supplied source;
its sampled values can therefore differ between runs. The separate large-count
calculation and comparison fixtures have the seeds and literal inputs recorded
in the audit JSON. This reproduction executes the historical experiment code;
the integrated arbitrary-integer solver has its own checks and benchmarks.

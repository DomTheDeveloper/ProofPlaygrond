# The Missing Sum: reproducible companion

`verify.py` is a standard-library Python companion to the paper. It checks exact
identities on a declared finite range and demonstrates a budgeted sum sieve. The
paper's arguments establish the general statements; passing finite tests does
not establish a theorem or a complexity lower bound.

Run from the repository root:

```sh
python3 problems/rsa/code/missing-sum/verify.py
```

The default outputs are `problems/rsa/artifacts/missing-sum/verification.json`,
`benchmark.csv`, and `inputs.csv`. An optional `--output PATH` chooses a different
directory, and `--budget 5000` sets the maximum candidate sums tested per query.
The source hash, deterministic input-manifest hash, seed, Python and host details,
individual measurements, and complete finite-test counts are recorded in JSON.
Timing values naturally differ on another run.

## What is checked

- Exact factor recovery from the sum, Euler totient, divisor sum, Carmichael
  function, and power sums of degrees 1 through 8, on all distinct odd prime
  pairs with primes at most 251. The degree-zero power sum is constant and is
  checked only as the recurrence's initial condition.
- The identity `phi(N) = lambda(N) * gcd(N-1, lambda(N))` for two distinct primes.
- All product-to-sum fibers of units for moduli 1 through 128. The product
  universally determines the sum exactly for the tested moduli 1, 2 and 4.
- For every odd prime modulus at most 127 and every nonzero product residue,
  the discriminant-square characterization and exact fiber cardinality
  `(ell + Legendre(N,ell))/2`.
- The three residue witnesses in the supplied draft; these witnesses are valid.
  What needs correction is the composite-ring root argument and the treatment
  of moduli 3 and 6. The output records explicit counterexamples to those steps.
- Honest `unknown` results when the candidate budget is exhausted or the supplied
  interval contains no proper factorization.

## Demonstration algorithm

The solver receives only `N`, an explicit candidate interval, a public budget,
and a shared table of quadratic residues modulo the listed small primes. The
benchmark wrapper derives its interval entirely from `N`, under the declared
promise that the distinct odd factors satisfy `q < p <= 2q`:

```text
ceil(sqrt(4*N)) <= p+q <= floor(sqrt(9*N/2)).
```

The wrapper does not prove that promise from `N`. A caller using an incorrect
promise may omit the true sum. Each candidate satisfies `s == N+1 (mod 4)`.
The solver first checks whether a base prime divides `N`, then rejects any sum
for which `s*s - 4*N` is not a square modulo a base prime. A passing candidate
is subjected to an exact integer-square, parity and product check. Modular
acceptance alone is never reported as factorization.

The verifier generates 48 distinct 20, 24, 28, 32, 36 and 40 bit semiprimes,
with four examples of each of two families at each size. The close family has
small prime differences; the separated family has approximately `p/q = 1.7`.
The generator's prime factors are held outside the solver and used only to
verify the result after it returns. `inputs.csv` deliberately publishes those
labels so the experiment is reproducible; they are synthetic test data.

The two worked examples, `10403 = 101*103` and `15481 = 113*137`, are evaluated
separately. Neither factor of either example is in the residue base (which ends
at 43). These tiny examples are illustrations, not RSA security tests.

## Costs and measurement scope

The JSON records the six requested costs separately:

| Cost | Measurement or bound |
| --- | --- |
| `T_build` | One construction of the shared quadratic-residue tables. |
| `T_setup` | Per-input N-only interval, input checks, N residues and initial sum. |
| `T_online` | Candidate generation and modular sieve, excluding exact checks. |
| `T_verify` | All exact square/parity/product checks on sieve survivors. |
| `S_index` | Raw table payload and a documented upper count of Python object sizes. |
| `S_peak` | Maximum RSS of the whole verification process; includes the interpreter and all output records. |

Input generation and finite identity verification have their own elapsed times;
they are not silently included in or charged to a query. The first-query cost
includes the full table construction. The amortized figure divides this one
construction by the 48 benchmark queries and includes their measured setup,
online and verification times. A shared virtualized host, one measured pass,
and small inputs make these timings illustrative; no scaling forecast is made.

For a conservative bit model, let `b = bit_length(N)`, `k` be the number of base
primes, `P` their sum, `C` the number of candidates visited and `R` the number
passing the modular sieve. Using schoolbook arithmetic, the implementation has
upper bounds `O(P log(P)^2)` for its table construction, `O(k b^2)` for setup,
`O(C k b^2)` for the candidate loop and `O(R b^2)` for exact verification. The
runtime is polynomial in the *number of candidates visited*; that candidate
count can be exponential in `b`. A machine word is not assumed to hold all of N.

The implementation stores one byte per quadratic-residue flag, so its raw index
uses `P` bytes (a packed implementation needs only `P` bits). Working integers
use `O(b + k log(max(base primes)))` bits, apart from Python overhead, the index
and accumulated experiment records. The JSON's measured RSS covers the whole
program, not a claimed isolated peak for one query.

Exact power-sum inversion uses a binary search in `s >= ceil(2 sqrt(N))`. For a
fixed positive degree this is polynomial in `b`. A variable degree must also be
charged: `p^k + q^k` has `Theta(k*b)` bits in the balanced case. The program does
not treat a binary-encoded huge exponent or its output as a unit-cost operation.

## Prior art and limits

The residue-image count, CRT combination and Fermat sieve are known techniques.
See Markus Hittmeir, [Integer Factorization as Subset-Sum Problem](https://arxiv.org/abs/2205.10074),
especially Lemmas 3.4 and 3.6, Remark 3.8 and Section 4. The modular
non-determination proof uses Dirichlet's theorem; a reference is Kiran S.
Kedlaya's [Notes on analytic number theory, Theorem 4.2](https://kskedlaya.org/ant/chap-primes-in-ap.html).

No large RSA challenge is factored here. These measurements establish neither
that factoring is hard nor that every factor-derived function is equivalent
to factoring. They do not reproduce the unsupported thousand-expression scans
in the supplied draft. The companion is executable verification, not a Lean
formalization, and no uncompleted formal proof is represented as complete.

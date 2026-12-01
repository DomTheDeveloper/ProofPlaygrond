# The Missing Sum — real extraction experiments

Reproducible code behind the four-task write-up. No external data, no network, seeds fixed.

- `verify.py`  — checks the memo's identities (phi=lambda*gcd(N-1,lambda); s=N+1-phi;
  |R_ell|=(ell+chi)/2; true s in R_ell; s=N+1 mod 4; N=2 mod3 => s=0 mod3; N=10403 worked example).
- `extract.py` — Task 1+4: segmented-sieve strategy vs plain Fermat baseline, balanced & close geometries.
- `wall.py`    — Task 1: primes needed so modulus M>W, resulting CRT-class count |R_M|, extrapolated to 2048.
- `cov.py`     — Task 3: coverage/guarantee — true s survives filters built from N ALONE (numpy sieve).
- `mitm2.py`   — Task 1: residue meet-in-the-middle actually returns the factors (correctness).
- `ceil2.py`   — Ceiling: best-case cost of all three strategies vs GNFS.

Run: `python3 verify.py` etc. Requires sympy, numpy.

Headline: every identity holds; all three extraction strategies are correct and all three are
EXPONENTIAL for balanced semiprimes (interval sieve ~2^{b/2}, CRT-class enum ~2^{0.41b},
MITM ~2^{0.205b}) — each far worse than GNFS (~2^117 at 2048 bits). The box question is well-posed;
these three natural attacks answer it negatively for the balanced case.

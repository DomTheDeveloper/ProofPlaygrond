# A245211 fixed points through least prime 397

Dominic A. Dabish (DomTheDeveloper), 27 November 2026.

Let

\[
T(n)=\sum_{d\mid n} d\,\tau(d).
\]

OEIS A245211 asks whether the positive solutions of

\[
T(n)=n(\tau(n)+1)
\]

consist only of \(21\).

## New certified statement

If a positive integer has a prime divisor at most \(397\), then it satisfies
the A245211 fixed-point equation exactly when it equals \(21\). Consequently
every other fixed point, if one exists, has least prime divisor at least
\(401\).

This is a computer-assisted partial result. It imposes no upper bound on the
integer, its exponents, or its largest prime factor. It does not settle the
global conjecture or establish research priority.

## Exact certificate

The earlier verified layers exhausted all least primes through \(389\),
covering 460,938 ordered exponent patterns. For least prime \(397\), the
exponent-budget inequality

\[
a\prod_{q>397}(e_q+1)\le396
\]

leaves exactly 19,619 further ordered exponent patterns.

Two independent exact programs exhaust the new layer.

* `search_fixed_points.py` uses integer arithmetic, forced prime divisors,
  modular residue filters, and monotone bounds for successive primes. It
  visits 237,708 search nodes and returns no fixed point.
* `check_fixed_points.py` uses exact rational normalized moments and
  independently bounds or forces each successive prime. It also returns no
  fixed point.

The cumulative count is

\[
460938+19619=480557
\]

ordered exponent patterns through least prime \(397\), with \(21\) the sole
fixed point.

## Reproduce

Run from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-397/verify_397.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-397/output.txt):

```text
397 19619 237708 [] 19619 []
480,557 exponent patterns through least prime 397; sole fixed point 21.
```

Jaroslav Krizek posed the original conjecture. This certificate extends the
previously published bound through least prime 389 by one complete least-prime
layer.

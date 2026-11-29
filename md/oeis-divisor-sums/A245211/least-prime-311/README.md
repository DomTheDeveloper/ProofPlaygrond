# A245211 fixed points through least prime 311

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

If a positive integer has a prime divisor at most \(311\), then it satisfies
the A245211 fixed-point equation exactly when it equals \(21\). Consequently
every other fixed point, if one exists, has least prime divisor at least
\(313\).

This is a computer-assisted partial result. It imposes no upper bound on the
integer, its exponents, or its largest prime factor. It does not settle the
global conjecture or establish research priority.

## Exact certificate

The earlier verified layers exhausted all least primes through \(307\),
covering 243,296 ordered exponent patterns. For least prime \(311\), the
exponent-budget inequality

\[
a\prod_{q>311}(e_q+1)\le310
\]

leaves exactly 12,541 further ordered exponent patterns.

Two independent exact programs exhaust the new layer.

* `search_fixed_points.py` uses integer arithmetic, forced prime divisors,
  modular residue filters, and monotone bounds for successive primes. It
  visits 726,547 search nodes and returns no fixed point.
* `check_fixed_points.py` uses exact rational normalized moments and
  independently bounds or forces each successive prime. It also returns no
  fixed point.

The cumulative count is

\[
243296+12541=255837
\]

ordered exponent patterns through least prime \(311\), with \(21\) the sole
fixed point.

## Reproduce

Run from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-311/verify_311.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-311/output.txt):

```text
311 12541 726547 [] 12541 []
255,837 exponent patterns through least prime 311; sole fixed point 21.
```

Jaroslav Krizek posed the original conjecture. This certificate extends the
previously published bound through least prime 307 by one complete least-prime
layer.

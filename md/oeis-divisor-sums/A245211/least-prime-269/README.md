# A245211 fixed points through least prime 269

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

If a positive integer has a prime divisor at most \(269\), then it satisfies
the A245211 fixed-point equation exactly when it equals \(21\). Consequently
every other fixed point, if one exists, has least prime divisor at least
\(271\).

This is a computer-assisted partial result. It imposes no upper bound on the
integer, its exponents, or its largest prime factor. It does not settle the
global conjecture or establish research priority.

## Exact certificate

The earlier verified layers exhausted all least primes through \(263\),
covering 168,445 ordered exponent patterns. For least prime \(269\), the
exponent-budget inequality

\[
a\prod_{q>269}(e_q+1)\le268
\]

leaves exactly 9,681 further ordered exponent patterns.

Two independent exact programs exhaust the new layer.

* `search_fixed_points.py` uses integer arithmetic, forced prime divisors,
  modular residue filters, and monotone bounds for successive primes. It
  visits 370,664 search nodes and returns no fixed point.
* `check_fixed_points.py` uses exact rational normalized moments and
  independently bounds or forces each successive prime. It also returns no
  fixed point.

The unique hard exponent pattern is \((13,1,1,1,1)\). Its least-prime local
moment is prime:

\[
T_{13}(269)=542512058959614745217387126772353.
\]

The programs contain a complete Lucas certificate for this prime.  The
integer forcing argument additionally uses the exact factorization

\[
2T_{13}(269)+1
=47137\cdot13974006881147\cdot1647238560869113,
\]

with complete recursive Lucas certificates for the two large factors. These
certificates make the final forced-prime recursion terminate without a
solution.

The cumulative count is

\[
168445+9681=178126
\]

ordered exponent patterns through least prime \(269\), with \(21\) the sole
fixed point.

## Reproduce

Run from the repository root with Python 3.10 or later.

```sh
python3 -I scripts/oeis-divisor-sums/A245211/least-prime-269/verify_269.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-269/output.txt):

```text
269 9681 370664 [] 9681 []
178,126 exponent patterns through least prime 269; sole fixed point 21.
```

Jaroslav Krizek posed the original conjecture. This certificate extends the
previously published bound through least prime 263 by one complete least-prime
layer.

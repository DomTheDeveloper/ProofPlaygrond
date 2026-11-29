# OEIS A245211: exclusion through least prime 641

Let

\[
A(n)=\sum_{d\mid n,\ d<n}d\tau(d).
\]

This certificate proves the following finite-support statement with no size
bound on `n`:

> If a positive integer `n` has a prime divisor at most 641, then
> `A(n)=n` if and only if `n=21`.

Equivalently, any other fixed point has least prime factor at least 643.
This is a computer-assisted partial result, not a proof of the global
conjecture.

The two inherited exact searches enumerate all 44,745 ordered exponent
patterns having least prime 641.  Eight expensive patterns are closed by
short exact arguments shared by both replays:

* five orderings of one exponent 9 among exponent-1 components force 1283;
  assigning it exponent 1 produces the forbidden factors 17 and 151, while
  assigning it exponent 9 forces a later exponent-1 prime whose moment has
  forbidden factor 3;
* `(1,33,1,1,1)` is excluded by the same forbidden factors when 1283 has
  exponent 1, or by four pairwise-coprime forced factors with only three
  remaining support slots when it has exponent 33;
* `(28,1,1,1,1)` has five pairwise-coprime forced factors above 641 but only
  four remaining slots;
* `(37,1,1,1,1)` forces the two prime factors of `T_37(641)`; solving the
  remaining rational equation leaves exactly 4,059 integers, none yielding
  two new primes.

Every large primality claim is checked by a complete recursive Lucas
certificate.  The remaining primality tests are deterministic trial
division.  Run:

```bash
python scripts/oeis-divisor-sums/A245211/least-prime-641/verify_641.py
```

Expected output is recorded in [output.txt](../../../../audit/oeis-divisor-sums/A245211/least-prime-641/output.txt).

Together with the previously published layers, the cumulative enumeration is
1,671,995 ordered exponent patterns through least prime 641, with 21 the sole
fixed point found.

# OEIS A245211: exclusion through least prime 643

Let

\[
F(n)=\sum_{d\mid n,\ d<n} d\,\tau(d).
\]

This certificate proves the following finite-support statement.

> For every positive integer `n` having a prime divisor at most `643`,
> `F(n) = n` if and only if `n = 21`.

Consequently, any other fixed point has least prime at least `647`.

This is a **computer-assisted partial result**. It is not a Lean proof or a
Left to Solve merge. The unrestricted A245211 conjecture remains open, and no
claim of research priority is made.

## Exact search

The verifier imports the two exact engines from the immutable least-prime-619
certificate and extends the cumulative search through the next prime layer.
They independently exhaust all `44,771` ordered exponent patterns having least
prime `643`:

- the integer divisibility/forced-factor engine visits `212,199` search nodes;
- the independent rational-inequality engine returns the same empty hit set.

Together with the earlier immutable layers, this covers `1,716,766` ordered
exponent patterns through least prime `643`.

## Exceptional branch

Both searches skip exactly one expensive shape,

\[
(9,1,1,1,1,1).
\]

Write `T_e(p) = sum_{j=0}^e (j+1)p^j`.  The verifier proves with complete
Lucas certificates that

\[
Q=T_9(643)=188151224373458788753382563
\]

is prime.  Here `tau(n)+1 = 321`, so `Q > 321` is forced into an
exponent-one component.  Then

\[
T_1(Q)=2Q+1=3\cdot1613\cdot77764506870617395640993.
\]

The prime `1613` is forced into another exponent-one component, but

\[
T_1(1613)=3227=7\cdot461.
\]

Both `7` and `461` are below the assumed least prime `643`, and neither divides
`321`; this is impossible.  The verifier checks every factorization and every
logical side condition exactly.

## Reproduction

From the repository root, with assertions enabled:

```sh
python scripts/oeis-divisor-sums/A245211/least-prime-643/verify_643.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-643/output.txt):

```text
643 44771 212199 [] 44771 []
1,716,766 ordered exponent patterns through least prime 643. The sole fixed point is 21.
```

The global conjecture was posed by Jaroslav Křížek.  The preceding structural
Lean reduction is merged as
[Left to Solve PR #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841).
Exact computation and this continuation are by
[@DomTheDeveloper](https://github.com/DomTheDeveloper).

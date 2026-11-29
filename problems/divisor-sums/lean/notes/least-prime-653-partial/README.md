# OEIS A245211: complete exclusion through least prime 653

Let
\[
F(n)=\sum_{d\mid n,\ d<n} d\,\tau(d).
\]

This certificate proves the exact computer-assisted statement:

> For every positive integer `n` having a prime divisor at most `653`,
> `F(n) = n` if and only if `n = 21`.

Equivalently, there is no fixed point whose least prime divisor is `653`.
Consequently every fixed point other than `21`, if one exists, has least
prime divisor at least `659`.

This is a **computer-assisted partial result**, not a Lean proof or a Left to
Solve merge. The unrestricted conjecture and research priority remain open.

## Final exponent-one branch

Put $T_e(p)=\sum_{j=0}^{e}(j+1)p^j$. If the least prime is `653` and
$v_{653}(n)=1$, then
\[
T_1(653)=1307.
\]
The prime `1307` is forced into the support because the standard exact bound
$3\tau(n)\le 4\cdot653$ gives $\tau(n)+1<1307$.

The sole expensive remaining exponent pattern is
$(1,9,1,1,1,1,1)$. In that shape the Lucas-certified prime
\[
8628087327877\mid T_9(1307)
\]
is forced into an exponent-one slot. But
\[
3\mid 2\cdot8628087327877+1,
\]
while `3` is smaller than the least prime and does not divide
$\tau(n)+1=641$, a contradiction. The recursive Lucas chain is included in
both checkers.

The integer engine uses exact numerator-denominator arithmetic, modular
residue filters, forced-prime placement and decreasing local-factor bounds.
The second engine independently uses `Fraction`, its own forced-prime search
and exact next-prime bounds. They both exhaust all `46,577` admissible ordered
exponent patterns at least prime `653` and return no hit. The integer engine
visits `7,723,968` counted nodes. With the earlier complete layers, cumulative
coverage is `1,808,252` ordered exponent patterns through least prime `653`.

## Reproduction

Run the verifier with assertions enabled:

```sh
python3 -I ../../scripts/least-prime-653-partial/verify_653.py
```

Expected output:

```text
653 46577 7723968 [] 46577 []
Every exponent pattern is excluded at least prime 653.
```

The global conjecture was posed by Jaroslav Křížek. The structural Lean
reduction is merged as
[Left to Solve PR #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841).
Exact computation and this continuation are by
[@domthedeveloper](https://github.com/DomTheDeveloper).

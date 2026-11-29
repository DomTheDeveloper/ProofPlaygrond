# OEIS A245211: stronger partial exclusion at least prime 653

Let
\[
F(n)=\sum_{d\mid n,\ d<n} d\,\tau(d).
\]

This certificate proves the exact partial statement:

> If the least prime divisor of a positive integer `n` is `653` and
> `v_653(n)` is not one of `1, 8, 28, 33, 81`, then `F(n) != n`.

This is a **computer-assisted partial result**. It strengthens the previous
six-exception certificate by eliminating the entire leading-exponent-13
branch. It does not raise the complete least-prime cutoff beyond `647`, is not
a Lean proof or a Left to Solve merge, and makes no claim of research
priority. The five displayed leading-exponent branches remain open at this
checkpoint, as does the unrestricted conjecture.

## New arithmetic certificate

Put $T_e(p)=\sum_{j=0}^{e}(j+1)p^j$. The new branch is closed by the complete
factorization
\[
T_{13}(653)=6862319\cdot8019485273745814583387438525839.
\]
The large factor is prime by recursive Lucas certificates. Their complete
$q-1$ factorizations and full-order witnesses are embedded independently in
both exact engines. The integer engine checks powers directly; the rational
engine additionally checks the corresponding gcd conditions.

For leading exponent 13, both engines exhaust 290 ordered exponent patterns
and return no hits; the forced-factor engine needs no residual search node.
Together with the previous certificate, the verifier covers 22,180 ordered
exponent patterns. The integer engine visits 682,318 search nodes in total,
and the independent exact-rational engine returns the same empty hit set.

## Reproduction

Run the verifier from this notes directory with assertions enabled.

```sh
python3 -I ../../scripts/least-prime-653-partial/verify_653.py
```

Expected output:

```text
653 22180 682318 [] 22180 []
All leading exponents except 1, 8, 28, 33, and 81 are excluded at least prime 653.
```

The global conjecture was posed by Jaroslav Křížek. The preceding structural
Lean reduction is merged as
[Left to Solve PR #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841).
Exact computation and this continuation are by
[@DomTheDeveloper](https://github.com/DomTheDeveloper).

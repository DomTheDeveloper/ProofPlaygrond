# OEIS A245211: partial exclusion at least prime 653

Let

\[
F(n)=\sum_{d\mid n,\ d<n} d\,\tau(d).
\]

This certificate proves the following exact partial statement:

> If the least prime divisor of a positive integer `n` is `653` and
> `v_653(n)` is not one of `1, 8, 13, 28, 33, 81`, then `F(n) ≠ n`.

This is a **computer-assisted partial result**. It does not raise the complete
least-prime cutoff beyond `647`, is not a Lean proof or a Left to Solve merge,
and makes no claim of research priority. The six displayed leading-exponent
branches remain open at this checkpoint, as does the unrestricted conjecture.

## Exact search

The verifier imports the two independent exact engines from the immutable
least-prime-619 certificate. It exhausts all `21,890` ordered exponent patterns
at least prime `653` whose leading exponent is outside the six-element set:

- the integer divisibility/forced-factor engine visits `682,318` search nodes;
- the independent exact-rational engine returns the same empty hit set.

The engines use exact integer and rational arithmetic. No floating-point
comparison or probable hit is accepted.

## Reproduction

From the repository root, with assertions enabled:

```sh
python problems/divisor-sums/lean/scripts/least-prime-653-partial/verify_653.py
```

[Expected output](../../audit/least-prime-653-partial/output.txt):

```text
653 21890 682318 [] 21890 []
All leading exponents except 1, 8, 13, 28, 33, and 81 are excluded at least prime 653.
```

The global conjecture was posed by Jaroslav Křížek. The preceding structural
Lean reduction is merged as
[Left to Solve PR #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841).
Exact computation and this continuation are by
[@DomTheDeveloper](https://github.com/DomTheDeveloper).

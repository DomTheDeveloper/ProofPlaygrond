# OEIS A245211: stronger partial exclusion at least prime 653

Let
\[
F(n)=\sum_{d\mid n,\ d<n} d\,\tau(d).
\]

This certificate proves the exact partial statement:

> If the least prime divisor of a positive integer `n` is `653` and
> `v_653(n)` is not one of `1, 81`, then `F(n) != n`.

This is a **computer-assisted partial result**. It strengthens the previous
three-exception certificate by eliminating the entire leading-exponent-33
branch. It does not raise the complete least-prime cutoff beyond `647`, is not
a Lean proof or a Left to Solve merge, and makes no claim of research
priority. The two displayed leading-exponent branches remain open at this
checkpoint, as does the unrestricted conjecture.

## New arithmetic certificate

Put $T_e(p)=\sum_{j=0}^{e}(j+1)p^j$. In the only expensive exponent pattern,
$(33,1,1,1,1)$, the two exact prime divisors
\[
87500087923\cdot650386329596897\mid T_{33}(653)
\]
are coprime to $545\cdot653^{33}$, where $545=\tau(n)+1$. Consequently
both divisors must be among the four exponent-one prime components of any
putative fixed point of that shape. Their primality is proved by complete
Lucas certificates in both engines. The integer engine checks all six
ordered placements. Exact decreasing-factor bounds, modular residue filters,
and a direct solution when only one unknown prime remains leave 4,369
certified search nodes and no solution. This argument does not require a
primality claim for the remaining cofactor of $T_{33}(653)$.

For leading exponent 33, both engines exhaust all 52 ordered exponent
patterns and return no hits. The second engine derives the next-prime bounds
independently with exact rational arithmetic and forced-prime placement.
Together with the previous certificate, the verifier covers 22,950 ordered
exponent patterns. The integer engine visits 819,775 counted search nodes in
total, and the independent exact-rational engine returns the same empty hit
set.

## Reproduction

Run the verifier from this notes directory with assertions enabled.

```sh
python3 -I ../../scripts/least-prime-653-partial/verify_653.py
```

Expected output:

```text
653 22950 819775 [] 22950 []
All leading exponents except 1 and 81 are excluded at least prime 653.
```

The global conjecture was posed by Jaroslav Křížek. The preceding structural
Lean reduction is merged as
[Left to Solve PR #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841).
Exact computation and this continuation are by
[@domthedeveloper](https://github.com/DomTheDeveloper).

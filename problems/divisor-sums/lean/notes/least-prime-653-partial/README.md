# OEIS A245211: stronger partial exclusion at least prime 653

Let
\[
F(n)=\sum_{d\mid n,\ d<n} d\,\tau(d).
\]

This certificate proves the exact partial statement:

> If the least prime divisor of a positive integer `n` is `653` and
> `v_653(n)` is not one of `1, 33, 81`, then `F(n) != n`.

This is a **computer-assisted partial result**. It strengthens the previous
four-exception certificate by eliminating the entire leading-exponent-28
branch. It does not raise the complete least-prime cutoff beyond `647`, is not
a Lean proof or a Left to Solve merge, and makes no claim of research
priority. The three displayed leading-exponent branches remain open at this
checkpoint, as does the unrestricted conjecture.

## New arithmetic certificate

Put $T_e(p)=\sum_{j=0}^{e}(j+1)p^j$. In the only expensive exponent pattern,
$(28,1,1,1,1)$, the exact divisor
\[
6971\mid T_{28}(653)
\]
is prime and is coprime to $465\cdot653^{28}$, where
$465=\tau(n)+1$. Consequently 6971 must be one of the four exponent-one
prime components of any putative fixed point of that shape. The integer
engine checks all four possible positions. Exact decreasing-factor bounds,
modular residue filters, and a direct solution for the final unknown prime
leave 133,070 certified search nodes and no solution. This argument does not
require a primality claim for the remaining 76-digit cofactor of
$T_{28}(653)$.

For leading exponent 28, both engines exhaust all 67 ordered exponent
patterns and return no hits. The second engine derives the next-prime bounds
independently with exact rational arithmetic and forced-prime placement.
Together with the previous certificate, the verifier covers 22,898 ordered
exponent patterns. The integer engine visits 815,406 counted search nodes in
total, and the independent exact-rational engine returns the same empty hit
set.

## Reproduction

Run the verifier from this notes directory with assertions enabled.

```sh
python3 -I ../../scripts/least-prime-653-partial/verify_653.py
```

Expected output:

```text
653 22898 815406 [] 22898 []
All leading exponents except 1, 33, and 81 are excluded at least prime 653.
```

The global conjecture was posed by Jaroslav Křížek. The preceding structural
Lean reduction is merged as
[Left to Solve PR #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841).
Exact computation and this continuation are by
[@domthedeveloper](https://github.com/DomTheDeveloper).

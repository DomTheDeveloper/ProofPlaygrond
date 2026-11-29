# OEIS A245211: exclusion through least prime 647

Let

\[
F(n)=\sum_{d\mid n,\ d<n} d\,\tau(d).
\]

This certificate proves:

> For every positive integer `n` having a prime divisor at most `647`,
> `F(n) = n` if and only if `n = 21`.

Consequently, any other fixed point has least prime at least `653`.

This is a **computer-assisted partial result**. It is not a Lean proof or a
Left to Solve merge. The unrestricted A245211 conjecture remains open, and no
claim of research priority is made.

## Exact search

The verifier imports the two exact engines from the immutable least-prime-619
certificate. They independently exhaust all `44,909` ordered exponent patterns
with least prime `647`:

- the integer divisibility/forced-factor engine visits `736,675` search nodes;
- the independent rational-inequality engine returns the same empty hit set.

Together with the previous immutable layers, this covers `1,761,675` ordered
exponent patterns through least prime `647`.

## Exceptional branches

Both searches skip five branches and the verifier closes all five exactly.

### Four orderings of `(13,4,1,1,1)`

Complete recursive Lucas certificates prove that

\[
T_{13}(647)=970762578647\cdot50279899112074078837835359
\]

is a product of two primes. Here `tau(n)+1 = 561`, so both primes are forced
into distinct remaining components. If the first occupies an exponent-one
component, its local moment forces the forbidden prime `5`. Hence it must
occupy the unique exponent-four component, leaving the second in an
exponent-one component; its local moment contains `3^4`, while `561` contains
only one factor `3`. This closes all four orderings.

### Shape `(72,1,1,1)`

Exact division gives

\[
T_{72}(647)=5\cdot2851\cdot C,
\]

where the posted 198-digit integer `C` is greater than one and coprime to
`585*2851*1901*3803`. The target is `tau(n)+1 = 585`. The factor `2851` and
any prime divisor of `C` therefore require two distinct exponent-one slots.
Then

\[
T_1(2851)=3\cdot1901,\qquad T_1(1901)=3803.
\]

The prime `1901` consumes the third slot, while the prime `3803` requires a
fourth. This is impossible. The verifier checks the exact identity,
coprimality, and primality of every explicitly used prime.

## Reproduction

From the repository root, with assertions enabled:

```sh
python scripts/oeis-divisor-sums/A245211/least-prime-647/verify_647.py
```

[Expected output](../../../../audit/oeis-divisor-sums/A245211/least-prime-647/output.txt):

```text
647 44909 736675 [] 44909 []
1,761,675 ordered exponent patterns through least prime 647. The sole fixed point is 21.
```

The global conjecture was posed by Jaroslav Křížek. The preceding structural
Lean reduction is merged as
[Left to Solve PR #12841](https://github.com/lefttosolve2/open-math-agents/pull/12841).
Exact computation and this continuation are by
[@DomTheDeveloper](https://github.com/DomTheDeveloper).

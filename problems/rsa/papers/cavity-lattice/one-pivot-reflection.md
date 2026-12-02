# One-pivot reflection for shared quadratic-image masks

December 2, 2026 · Dom the Developer

A complete elementary lemma about a restricted candidate-localization model, not an unconditional factoring algorithm or a claim of publication priority. The translation-only baseline is P. Stănică, *Improved deterministic integer factorization by quadratic-image sieving*, arXiv:2611.06580 (2026), Propositions 3.5–3.6 and Lemma 3.4.

## Theorem

Let \(m\) be a squarefree product of odd primes. Suppose each row \(r\) has an integer candidate index \(j_r\in[-B_r,B_r]\), with \(B_r\le B\), and for every \(\ell\mid m\) a known nondegenerate quadratic \(Q_{r,\ell}\in\mathbb F_\ell[X]\) such that \(j_r\bmod\ell\in Q_{r,\ell}(\mathbb F_\ell)\). Let one selected prime \(h\mid m\) satisfy \(h\equiv3\pmod4\).

There exist a row-specific sign \(s_r\in\{-1,1\}\) and a translation \(c_r\in[0,m-1]\) such that every true transformed index \(e_r=s_r j_r+c_r\) lies in the **same** periodic set \(E\), with the same common interval \([-B,B+m-1]\) as the translation-only construction. The number of retained residues per period is
\[
 |E\bmod m|=\frac{h+1}{2}\prod_{\substack{\ell\mid m\\\ell\ne h}}
 \left(\ell-\frac{\ell-\chi_\ell(-1)}4\right).
\]
Here \(\chi_\ell\) is the quadratic character. Thus relative to the universal translation-only product mask the exact complete-period ratio is \(2(h+1)/(3h-1)\). At \(h=19\) this is \(5/7\); asymptotically in \(h\) it approaches \(2/3\). No full-period density assertion alone gives an exact finite-window ratio; use periodic prefix counts.

## Proof

Write each quadratic image as \(u_{r,\ell}+A_{r,\ell}R_\ell\), where \(A_{r,\ell}\ne0\), and \(R_\ell\) is the set of squares including zero, by completing the square. Set \(s_r=\chi_h(A_{r,h})\), interpreted as the integer \(+1\) or \(-1\). Since \(\chi_h(-1)=-1\), the coefficient \(s_r A_{r,h}\) is a square modulo \(h\). At the pivot take \(c_r\equiv-s_r u_{r,h}\pmod h\), placing the image in \(R_h\). At every other prime choose the local translation \(-s_r u_{r,\ell}\) if \(s_r A_{r,\ell}\) is a square, or \(1-s_r u_{r,\ell}\) otherwise. Its image is then \(R_\ell\) or \(1+S_\ell\), with \(S_\ell\) the nonsquares together with zero. The union is the canonical translated mask of Stănică, Proposition 3.5; its size is \(\ell-(\ell-\chi_\ell(-1))/4\). CRT produces one \(c_r\in[0,m-1]\). The common interval is unchanged by reflection because the initial intervals are symmetric. CRT also multiplies the local cardinalities, and the displayed ratio follows by substituting \(\chi_h(-1)=-1\). All operations use known row data, not a hidden factor.

For a sorted retained period list \(M\subset[0,m-1]\), let \(F(x)=\lfloor x/m\rfloor |M|+\#\{u\in M:u<x\bmod m\}\) using least nonnegative residues, valid even for negative \(x\). Then \(F(U+1)-F(L)\) counts retained integers in every inclusive interval \([L,U]\). This follows by extracting complete periods and the residual prefix, or by observing \(F(x+1)-F(x)=1_{x\bmod m\in M}\).

## Compatibility with the residue-known coefficient lattice

With the notation of Stănică Lemma 3.4, use a signed index \(j=(aq+bp-\tau)/m^2-\tau_0\), with \(p\equiv\sigma\pmod m\). Its quadratic image has coefficient \(aN/\sigma^3\bmod\ell\), nonzero when \(\gcd(aN\sigma,m)=1\). The sign change does not require selecting a longer vector or expanding the signed interval. More directly, if \(\beta\) is a unit modulo \(N\), \(\alpha=\beta^{m^2}\), and \(v=\beta^{aN+b-\tau-m^2\tau_0}\), then for a true index \(j\),
\[
\alpha^j\equiv v\pmod p.
\]
Indeed \(aq+bp\equiv aN+b\pmod{p-1}\). Hence the transformed giantstep \(v^{s_r}\alpha^{c_r}\) collides with \(\alpha^{e_r}\) modulo \(p\). Negative powers are defined using unit inverses; if the base is not a unit, its gcd with \(N\) is checked before using the identity. The corresponding decoder uses \(j=s_r(e_r-c_r)\), so no information about the original integer candidate is lost. Exact equalities modulo \(N\) must be handled separately (for a true integer coordinate, the discriminant decoder applies); a proper nontrivial gcd is always verified by division.

This lemma reduces the size of one shared mask without changing the selected coefficient vectors, their number, or their geometric error bounds. It does not show that every row is regular, provide a high-order base, reduce the number of giantsteps, or replace a collision backend. When all other costs are charged, an end-to-end speedup over the optimized published algorithm is not established here. In particular, the lemma changes no established exponent and gives no claimed GNFS improvement or RSA-280 factorization.

## Reproduction of the mask cardinalities

The following self-contained Python 3 fragment constructs the two masks directly. It checks the two auxiliary moduli used in the bounded experiment (133 and 1729); it is a cardinality check, not a factoring benchmark.

```python
from math import prod
for primes in [(7, 19), (7, 13, 19)]:
    m = prod(primes)
    R = {l: {x*x % l for x in range(l)} for l in primes}
    T = {l: R[l] | {(1+x) % l for x in range(l)
                    if x == 0 or x not in R[l]} for l in primes}
    a = sum(all(i % l in T[l] for l in primes) for i in range(m))
    b = sum(all(i % l in (R[l] if l == 19 else T[l])
                for l in primes) for i in range(m))
    assert 7*b == 5*a
    print(m, a, b)
```

Expected output: `133 70 50` and `1729 700 500`.

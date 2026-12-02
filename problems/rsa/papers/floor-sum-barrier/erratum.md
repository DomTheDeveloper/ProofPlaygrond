# Erratum: limits of the subgroup-period and curved-count claims

December 1, 2026 · mathematical audit of [the barrier note](paper.md)

The elementary power-map fiber identity in Appendix A is correct. Its interpretation as a universal class-number-grade obstruction is not. This erratum proves the missing symmetry case and documents three independent qualifications. It claims no new factorization algorithm, complexity lower bound, or RSA-280 factor.

## 1. A complete-period cancellation theorem

Let `l` be an odd prime, `d >= 1`, `g = gcd(d,l-1)`, and let `H` be the subgroup of nonzero d-th powers in F_l. Use least nonnegative integer representatives. If `(l-1)/g` is even, then

    sum_{x=0}^{l-1} (x^d mod l) = l(l-1)/2.

Proof. The order of H is (l-1)/g. Since H is cyclic of even order it contains the unique element of order two, namely -1. Multiplication by -1 pairs the nonzero representatives h and l-h without fixed points. Every pair has integer sum l, so the representative sum of H is l|H|/2. The d-th power map has exactly g preimages for every member of H; the zero term is zero. Multiplying by g proves the identity.

In particular, every odd d has this cancellation for every odd prime l: g is odd and l-1 is even. It also applies to even d whenever the image subgroup has even order. Thus even a nontrivial subgroup can have a completely elementary first moment, independent of any class number. The special case l=7, d=3 has H={1,6}, g=3 and first moment 21.

For l=3, d=2, the first moment is 2, not 3-3h(-3)=0. The exceptional discriminant -3 needs the usual unit correction. The class-number corollary in Appendix A must retain the restriction l>3 already stated in section 3.

This establishes a symmetry of full periods, not a general algorithm or lower bound for arbitrary incomplete polynomial sums or variable-offset crossing strips. A computational reduction from such a restricted strip family to class numbers would require a separate proof. Known algorithms for a related subproblem do not establish a lower bound on the original problem.

## 2. Endpoint convention and denominator

The Taylor envelopes agree at u=0. For example, N=77, L=7 gives both envelope values equal to 11 there. The unmodified difference of floors is zero at that column despite an exact integer point on the curve. Consequently the statement that every factor in the closed window is necessarily counted is false as written. The difference counts a half-open vertical interval; coincident endpoints do not count. No empty-window certificate using the displayed formula alone can assert that its left endpoint is excluded.

Also, the consecutive Taylor envelopes have denominators L^(d+1) and L^(d+2), respectively, unless their numerators are explicitly rescaled to a common denominator. In the stated ordering the degree d must be even. These are algebraic qualifications to section 1, not evidence of an accelerated counter.

## 3. Complexity qualifications

The exponent formula in the note is conditional. At fixed finite d, substituting alpha=1/2 gives 1/4+1/(2(d+2)), strictly above 1/4. The table's limiting exponents must not be interpreted as finite-degree bounds. In particular, a limiting comparison does not establish the asserted cost for an executable algorithm. An argument with growing d must separately bound uniform degree and operand-size costs.

No proven lower bound follows from the absence of a known fast class-number algorithm. A sub-square-root bound alone also does not imply an improvement over a fourth-root bound. Section 5's claims of impossibility and equivalence should be read only as open questions, and a constant strip volume is not a worst-case bound on the number of integer lattice points.

## 4. Independent bounded check

On December 1, 2026, an independent Python integer-arithmetic check enumerated the 167 odd primes below 1000, and all degrees 1 through 16: 2672 prime/degree pairs, of which 1759 had even image order, including 1336 odd-degree cases. All 1759 satisfied the theorem. The other 913 cases were not asserted to satisfy it. Setup took 0.000988 s; checks took 1.471006 s with tracemalloc enabled. Peak traced Python allocations were 6836 bytes (not process RSS). There was no index, target-number computation, or external compute.

Reproduction:

```python
from math import gcd, isqrt
from time import perf_counter
import tracemalloc
tracemalloc.start()
t = perf_counter()
ps = [p for p in range(3, 1000, 2)
      if all(p % k for k in range(2, isqrt(p)+1))]
t1 = perf_counter()
cases = paired = odd = unpaired = 0
for p in ps:
    for d in range(1, 17):
        g = gcd(d, p-1)
        actual = sum(pow(x, d, p) for x in range(p))
        cases += 1
        if ((p-1)//g) % 2 == 0:
            assert actual == p*(p-1)//2
            paired += 1
            odd += d % 2
        else:
            unpaired += 1
assert (len(ps), cases, paired, odd, unpaired) == (167,2672,1759,1336,913)
assert sum(pow(x, 3, 7) for x in range(7)) == 21
assert sum(pow(x, 2, 3) for x in range(3)) == 2
print(t1-t, perf_counter()-t1, tracemalloc.get_traced_memory()[1])
```

The original subgroup identity remains valid, and the exact polynomial-stride theorem in the separate cavity-lattice note is unaffected. This erratum is a correctness result, not a new candidate-localization result.

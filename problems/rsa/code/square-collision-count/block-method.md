# Exact collision counting with factorial blocks

For a promised input \(N=pq\) with distinct odd primes \(p<q\), let \(C(N)\) count all ordered pairs of residues with equal squares. For a prime \(r\), the two lines \(x=y\) and \(x=-y\) contain \(2r-1\) distinct pairs. They intersect once at the origin. The Chinese remainder theorem gives \(C(N)=(2p-1)(2q-1)\).

The evaluator takes only \(N\). After testing primes through 47 and a bounded number of Fermat midpoints, it searches odd integers in increasing contiguous batches through \(\lfloor\sqrt N\rfloor\). Batch side caps grow as \(1,2,4,\ldots\), with a user-specified last cap. Side cap \(k\) allows at most \(k^2\) candidates. Thus small factors can be reached without allocating polynomials sized to a large cofactor.

Suppose \(d\) odd indices have been covered and the next batch has width \(w\). An index \(i\) represents the candidate \(2i+1\). Set \(b=\lceil\sqrt w\rceil\) and \(h=\lfloor w/b\rfloor\). Build over \(\mathbb Z/N\mathbb Z\) the polynomial

\[
P_b(X)=\prod_{i=1}^b(X+2i+1).
\]

At \(X=2(d+jb)\), its value is the product of the \(j\)-th block of \(b\) candidates. For \(j=0,\ldots,h-1\), evaluate these values together using a monic subproduct/remainder tree. Monic divisors permit polynomial remainders over the composite residue ring. Multiply the evaluations and the remaining \(w-hb<b\) odd candidates modulo \(N\), then take one gcd with \(N\).

Every candidate is strictly below \(q\). It follows that the gcd is either 1 or \(p\), even when a batch contains multiple multiples of \(p\). The candidate \(p\) lies in the range searched if the user supplies a sufficient cap. The run therefore returns the exact count. A budget exception identifies the last odd candidate inspected. With default cap 4096 the guaranteed odd prefix reaches \(47 + 2(1+4+\cdots+4096^2)=44{,}739{,}289\), or the greatest odd integer at most the square-root search endpoint if that comes first.

For a batch of width at most \(b^2\), both the polynomial degree and the number of evaluation points are at most \(b\). Let \(M_R(b)\) denote the ring-operation cost of multiplying polynomials of degree at most \(b\) over \(R=\mathbb Z/N\mathbb Z\). Balanced product and monic remainder trees use \(O(M_R(b)\log(2b))\) ring operations under the usual regularity condition on multiplication costs. There is one integer gcd per batch. Geometric growth gives a largest necessary side of \(O(\sqrt p)\) and \(O(\log(2p))\) gcds. With fast modular polynomial arithmetic the bit cost is \(\widetilde O(\sqrt p\log N)\) plus the fixed number of integer square-root checks. In the balanced worst case this is \(\widetilde O(N^{1/4}\log N)\). For an \(n\)-bit input that scale is exponential in \(n\). A fixed cap bounds the implemented search, so a general input can exhaust the budget.

The block method is a variant of the classical Pollard–Strassen algorithm. Costa and Harvey describe the classical bound and later improvements. FLINT documents the multipoint evaluator used here. Harvey and Hittmeir gave a separate deterministic factorization algorithm with exponent \(1/5\), which also yields a theoretical upper bound for exact collision counting on this promise.

- [Costa and Harvey, Faster deterministic integer factorization](https://doi.org/10.1090/S0025-5718-2013-02707-X)
- [FLINT, modular multipoint evaluation](https://flintlib.org/doc/fmpz_mod_poly/_fmpz_mod_poly_evaluate_fmpz_vec.html)
- [Harvey and Hittmeir, A log-log speedup for exponent one-fifth deterministic integer factorisation](https://doi.org/10.1090/mcom/3708)

## Bounds after an inconclusive batch

Set \(s=\text{last checked odd candidate}+2\), \(A=\lceil\sqrt N\rceil\) and let \(t\) be the number of unsuccessful Fermat midpoint tests. Then \(s\le p\le\sqrt N\). Since \(x+N/x\) decreases on \((0,\sqrt N]\), the integer \(p+q\) is at most \(s+\lfloor N/s\rfloor\). Also, the actual midpoint \((p+q)/2\) is at least \(A+t\). Substitution into \(C(N)=4N+1-2(p+q)\) gives the following inclusive interval.

\[
\max\{0,4N+1-2(s+\lfloor N/s\rfloor)\}\;\le C(N)\le\;4N+1-4(A+t).
\]

The exception fields are `lower_count` and `upper_count`. Use `--show-interval` to print them on a bounded CLI run that exhausts its budget.

## Full factorization benchmark

`--method flint-factor` invokes FLINT's integer factorization, verifies both distinct prime factors and their product, then computes the exact count. It has no block budget or time limit in the evaluator. The benchmark wrapper applies a separate process timeout to each synthetic input. The default CLI method remains `blocks`.

The fixed products range from 80 to 160 bits. For each bit length \(b\), put \(k=b/2\). Choose starting integers \(12\cdot 2^{k-4}+u_p\) and \(14\cdot 2^{k-4}+u_q\), where \(u_r\) is the big-endian SHA-256 digest of the UTF-8 string `ordered-square-collisions/v1/{b}/{r}` reduced modulo \(2^{k-4}\). Here `{b}` is the decimal bit length and `{r}` is the character `p` or `q`. Take the next prime strictly above each starting integer. These distinct bands ensure the factors are separated by at least about \(2^{k-4}\). All five predetermined inputs are included.

Each fixture contains the known factors and expected count. The benchmark independently checks full-order primality certificates with integer modular exponentiation and gcd, and trial divides certificate leaves below one million. It recomputes the expected count from the construction. The timed worker receives only \(N\), with one fresh process per input. The reported time includes the first import of FLINT, full factorization, both primality checks, and final arithmetic. Startup of the Python interpreter and checking the independent fixture are outside the timed interval.

Run `python benchmark_flint_factor.py --timeout 60` alongside the fixture JSON. The full decimal results and single-run times are in `flint-factor-benchmark.txt`.

- [python-flint integer factorization API](https://python-flint.readthedocs.io/en/latest/fmpz.html)
- [FLINT primality check](https://flintlib.org/doc/fmpz/fmpz_is_prime.html)

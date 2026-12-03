# Sawtooth Binary Search: the comparator subseries

[Implicit midpoint counts in Sawtooth Search](../papers/sawtooth-implicit-ranks/) · [Counting Sawtooth survivors without scanning the interval](../papers/hurwitz-prefix-ranks/) · [Sawtooth Search IV](../papers/sawtooth-search-iv/) · [Hurwitz Cutoff Proof](../papers/hurwitz-cutoff/)

Sawtooth Binary Search arranges each distinct-prime semiprime \(N=pq\), with
\(p>q\), on the row labelled by its larger prime \(p\).  The outer search is a
binary search over possible rows.  Its central question is the comparator

\[
\operatorname{hilo}(N,R)=
\begin{cases}
\texttt{HIGHER},&p>R,\\
\texttt{FOUND},&p=R,\\
\texttt{LOWER},&p<R.
\end{cases}
\]

The binary search takes logarithmically many certified turns.  Producing one
turn from \(N\) alone is the difficult part.  This subseries collects the
formulas, exact algorithms, bounded certificates, counterexamples and
predictive experiments developed for that question.

## Contents

- [Inverting the sawtooth](https://domthedeveloper.com/math/problems/rsa/sawtooth-search/#inverting-the-sawtooth) proves the product-to-position formula and reports build and query costs.
  Run `python code/sawtooth_inverse.py 35` for the existing factor-search path or
  `python code/sawtooth_inverse.py --prime-cap 17 6 35 143 221` to reuse one bounded prime-product tree.

- [Sawtooth Search III](../papers/sawtooth-search-iii/) gives an exact comparator from two class-number sums.
- [Formula catalogue](FORMULAS.md) gives the mathematical statement behind
  every comparator family and records its cost and logical status.
- [Research catalogue](paper.pdf) is the illustrated 16-page companion.
- [`code/sawtooth_search.py`](code/sawtooth_search.py) is the current search.
  It uses an exact, stateful comparator with a configurable work limit.
- [`code/hilo_catalog.py`](code/hilo_catalog.py) contains inspectable reference
  implementations of the historical comparator families.
- [`code/verify.py`](code/verify.py) checks the current search and repeats the
  ten-method finite comparator audit.

## Current implementation

For a numerical cut \(R>\sqrt N\), after checking equality, put

\[
C=\left\lfloor\frac{N-1}{R}\right\rfloor.
\]

Then

\[
p>R\iff q\le C
\iff \gcd\!\left(N,\prod_{2\le d\le C}d\right)>1.
\]

The last product may be restricted to primes.  The current implementation
combines segmented prime batches, modular gcd products and a wheel-filtered
Fermat half-sum search.  It reuses certified lower and upper bounds for \(q\)
across all binary-search cuts.

With `max_work=None`, the comparator continues until it proves a direction or
finds a factor.  With a finite work limit, it either returns verified factors
or raises `SearchLimitExceeded`.  A bounded failure is an abstention, never a
guessed turn.

```python
from sawtooth_search import getPairs

print(getPairs(143, max_work=None))
# (13, 11)
```

The implementation accepts arbitrarily large Python integers, including
2,048-bit inputs.  Support for the input size does not imply practical
factorization of an arbitrary balanced 2,048-bit semiprime.  The remaining
cost can still be exponential in the bit length.

## Evidence status

The exact reference implementations agreed on all 16,465 product-and-pivot
cases in the finite audit.  The current full search was also checked on all
1,035 products of two distinct primes below 200.  These tests verify the code
on finite domains.  The formulas in [FORMULAS.md](FORMULAS.md) explain which
methods are universally exact, conditional on a supplied witness, exact only
after exhausting a finite region, or heuristic.

No result in this directory claims a polynomial-time classical factorization
algorithm for general semiprimes.  The comparator is equivalent to the hard
part of the search.  A total comparator that ran in time polynomial in
\(\log N\) for arbitrary cuts would recover \(p\) with \(O(\log N)\) calls.

## Related sawtooth papers

- [The information in a semiprime sawtooth](../sawtooth/)
- [Where the 81.12% comes from](../sawtooth-votes/)
- [How much does a tooth path reveal?](../sawtooth-information/)
- [Where the two searches split](../sawtooth-paths/)
- [Certified sawtooth decisions for balanced semiprimes](../papers/sawtooth-regulator/)
- [Historical studies and evidence](../artifacts/sawtooth/)


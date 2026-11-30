# The Missing Sum

## Algebra, Residues, and the Road to RSA Factoring

by **@domthedeveloper** · November 30, 2026

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Paper page](index.html) · [Reproducible code](../../code/missing-sum/) · [Measurements and witnesses](../../artifacts/missing-sum/)

This note gives complete written proofs of exact semiprime recovery from the sum and other specified hints, a restricted dichotomy for fixed integer polynomial measurements, the exact criterion for a product residue to determine the sum universally, and the compatible sum sets that public residues actually reveal. It connects those results to certified candidate lists, CRT, Fermat search, approximation precision, and the sawtooth higher/lower objective.

The core recovery identities are classical, and the residue-image sieve has direct prior art in Markus Hittmeir's *Integer Factorization as Subset-Sum Problem*. The paper credits those sources, corrects the broader public/private claims, and provides a reproducible baseline. It does not claim a general polynomial-time classical factoring algorithm or a new Lean formalization.

### Main statements

- Every symmetric polynomial is a polynomial in `p+q` and `pq`.
- An exact polynomial hint recovers the factors by a finite univariate root list whenever it is nonconstant on `XY=N`. For a fixed polynomial not in `Z[XY]`, there are only finitely many exceptional inputs.
- For distinct-prime semiprimes, `phi(N) = lambda(N) * gcd(N-1, lambda(N))` when the exact Carmichael value is supplied.
- On prime pairs coprime to a fixed modulus `m`, the product residue universally determines the sum residue exactly when `m` divides `4`.
- For an odd prime `ell` not dividing `N`, the compatible sum residues are exactly those for which `s*s-4*N` is a square modulo `ell`; their count is `(ell+Legendre(N,ell))/2`.
- A certified polynomial-size candidate list containing the true sum gives polynomial-time recovery if generating the list also takes polynomial time.

### Reproduction

From the repository root:

```sh
python3 problems/rsa/code/missing-sum/verify.py
python3 problems/rsa/code/missing-sum/make_figures.py
cd problems/rsa/papers/missing-sum
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The verifier uses only the Python standard library. The figure script requires NumPy and Matplotlib. Building the PDF requires a standard LaTeX installation with the packages declared in `paper.tex`.

All mathematical counts and exact witnesses are reproducible. The archived timings describe one measured pass on the recorded host; reruns naturally change them. The PDF records the original measured edition rather than automatically replacing its measurements on each verification run.

[RSA collection](../../) · [Mathematics work](../../../../) · [Personal site](https://domthedeveloper.com/)

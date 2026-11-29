# A real L-function measurement for the sawtooth factor search

28 November 2026 · Balanced products with two distinct 1024-bit primes

A single real number rounded to the nearest 1/128 identified the correct side of the first arithmetic midpoint on all 30 independently generated 2048-bit products. The readings for those products came from the known factors. When given the product alone, a lattice search recovered all four deliberately constructed near-midpoint pairs and none of the 30 independent pairs. All successful factorizations were verified by integer division.

![The first harmonic, its doubling curve, and the observed margins](Harmonic-Sign-Map.png)

| Test | Inputs available to the computation | Result |
| --- | --- | --- |
| Apply identical polynomial tests at the first midpoint and near the upper endpoint | Only the 34 products | Four midpoint controls factored. All 30 independent cases had an empty certified midpoint window of radius \(2^{408}\). All 34 had a certified direction near the upper endpoint. |
| Compare the first cutoff with one real harmonic, rounded to 1/128 | Product plus a reading calculated from its known factors | 18 left and 12 right among the 30 independent cases. Four near-midpoint cases gave an unresolved comparison. |
| Recover the full pair using adaptive real readings to 1/64 and a lattice | Product plus an ordered sequence of readings calculated from the known factors | 30/30 after 205 readings with a five-dimensional lattice. All six fresh independent cases also succeeded after 195 readings with a seven-dimensional lattice. |
| Evaluate the analytic signal directly on small products | Only the product, a gcd scan and Hurwitz zeta evaluations | Eight products recovered by the adaptive complex-phase calculation. The real first harmonic was evaluated directly on all eight and certified seven first directions. |

## The direction and the shape

Write \(N=pq\), \(p>q\), \(U=2^{1024}-1\), and \(z=\log_2(p/q)\). Equal factor bit lengths put \(z\) strictly between 0 and 1. A proposed row cutoff \(t\) corresponds to \(z_t=\log_2(t^2/N)\). Since \(p=\sqrt N\,2^{z/2}\), a comparison of the two logarithms determines which side contains the row. The arithmetic midpoint in these tests is \(t=\lfloor(\lceil\sqrt N\rceil+U)/2\rfloor\). An exact prime-count median can have a different cutoff. For the 24 archived products we also applied the same real reading to both ends of the earlier certified enclosure for the equal-prime-count median. All 24 comparisons were decisive, with 14 left and 10 right. [Prime-row decisions](data/archived-scalar-rank.json)

Let \(\chi_{0,N}\) be the principal Dirichlet character modulo \(N\). The omitted Euler factors give an entire continuation
\[
 F_N(s)=L(s,\chi_{0,N})/\zeta(s)=(1-p^{-s})(1-q^{-s}).
\]
At the public heights \(s_m=4\pi i m/\ln N\), the two prime phases are complex conjugates. Direct multiplication yields
\[
 D_m=F_N(s_m)=2-2\cos\!\left(2\pi m\frac{\ln(p/q)}{\ln N}\right),\qquad 0\le D_m\le4.
\]
The first cutoff uses \(m=1023\) for every 2048-bit product. Its imaginary height is about 9.06. At a candidate cutoff replace \(p/q\) in the cosine by \(t^2/N\) to obtain \(D_m(t)\). On the first increasing half-wave, \(D_m>D_m(t)\) means \(p>t\). If the whole error interval lies below the threshold, \(p<t\). For every balanced 2048-bit input, \(2m/\log_2N=2046/\log_2N<1\), so every admissible row is in this half-wave.

The exact doubling law gives a quadratic curve
\[
 \boxed{D_{2m}=D_m(4-D_m).}
\]
Equivalently, \(D_m/4\) follows the logistic map with parameter four. Repeated application from one rounded input amplifies uncertainty. The factor-recovery experiment requests fresh measurements at public adaptive heights. For the related fixed-height phase formulation and the binary-reflected Gray code of \(z\), see [the derivation](proofs.md).

## What the products alone established

All 34 inputs went through the same two window tests. The first window was \([t-X,t+X]\), with \(X=2^{408}\). The second was \([U-2X,U]\). Every result has polynomial coefficients that can be checked from \(N,t,X\) with integer arithmetic. Each empty upper window proves \(p<U-2^{409}\), an actual direction decision near the upper edge. Each empty central window proves \(|p-t|>2^{408}\). Both sides of that central window remain possible to the test.

Six independent pairs and four controls were newly generated. The other 24 independent pairs came from the earlier blind trials. Independent prime candidates were drawn separately, conditioned on their ordered product having 2048 bits. For each control we deliberately placed \(q\) near \((2p-U)^2/p\), so that the public midpoint lay near \(p\). The four offsets \(|p-t|\) have 403 or 404 bits. Two are on each side. All four differences \(p-q\) have 1022 bits. Proximity to the public midpoint is the built-in feature that makes the four successes possible. A single-process run took 0.53 to 0.61 seconds per conditioned product for the midpoint computation and certificate check, excluding generation and primality testing. [Per-input timings](data/midpoint-timings.json)

All 68 distinct 1024-bit factors have Euler–Jacobi checks against all 42,602 primes through 514,089. The 48 archived records were carried forward. The 20 new records were computed in this run. The primality implication uses the explicit least-witness theorem under Dirichlet GRH. Integer division alone verifies every reported nontrivial split. [Primality theorem](https://www.math.ksu.edu/about/personal/xiannan/papers/QuaResL1ver2Sound.pdf) · [Formal Dirichlet GRH verification](https://math.mit.edu/~drew/grh/)

## How many measurements suffice

A search step arranges for a cosine to be monotone across the current interval. The uncertainty in a rounded real observation confines \(z\) to an overlapping interval one eighth as wide. After \(r\) readings the width is \(8^{-r}\). These are intervals in the log ratio. Their endpoints need not be prime ranks. The derivation gives a uniform error tolerance and all constants. [Proofs and frequency bounds](proofs.md)

| Reading count | Result for a balanced 2048-bit input | Status |
| ---: | --- | --- |
| 1 | First interior midpoint where the reading clears the threshold | Directly checked on 30 independent and four conditioned inputs using simulated readings |
| 170 | Approximation within \(N^{1/4}\) of the larger prime, followed by standard small-root recovery | Consequence of Cohn–Heninger Theorem 1.1. The full-size lattice at this budget was not run. |
| 180 | A 19-dimensional lattice has a sufficient explicit determinant bound | Finite-constant calculation |
| 195 | A seven-dimensional lattice finishes | Six fresh independent inputs, with checked polynomial certificates |
| 205 | A five-dimensional lattice finishes | All 30 independent inputs, with checked polynomial certificates |
| 341 | Ordinary integer rounding and division finish | All 30 independent inputs |

For the first midpoint, the full gridded data give this check on sensitivity to precision.

| Grid step for \(D_{1023}\) | 1/4 | 1/8 | 1/16 | 1/32 | 1/64 | 1/128 | 1/256 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Independent directions certified, out of 30 | 26 | 28 | 30 | 29 | 29 | 30 | 30 |
| Conditioned directions certified, out of 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

A finer nearest-rounding grid moves the bin boundaries. Consequently, two adjacent precision settings can disagree on whether a particular bin crosses the cutoff. For the 1/128 grid the closest independent measured gap was 0.01263, against an absolute allowance of 0.00390625. These counts describe these particular products.

## Obtaining a reading

On eight small test products we computed \(F_N\) from a full period of the character by summing Hurwitz zeta values over the nonunits,
\[
 F_N(s)=1-\frac{N^{-s}}{\zeta(s)}\sum_{\substack{1\le a\le N\\(a,N)>1}}\zeta(s,a/N).
\]
This route accepts only \(N\). It visits \(N\) residues, and even the count of the nonunits gives \(p+q-1\). For \(N=29{,}747\), two complex readings confined \(z\) first to \([3/8,1/2]\) and then to \([391/1024,407/1024]\). The final divisibility check returned \(197\) and \(151\). The same product also gave a direct real reading \(D_7\approx148/128\), below the public threshold 2.53643 at \(t=214\).

For the full-size spectral experiments the evaluator used the answer key to manufacture measurements. The independent decoder accepted only \(N\) and the rounded numbers. At 205 readings the requested imaginary height can already reach \((2\pi/\ln 2)2^{612}\). At the 170-reading theoretical limit it can reach \((2\pi/\ln 2)2^{507}\). The indices have short binary descriptions. A uniform classical way to obtain the corresponding values rapidly from the product would complete this approach. Even a product-only measurement at the first height to absolute error \(1/256\) would directly test the first-direction result.

The verified Dirichlet GRH theorem concerns zeros in the critical strip. The terms carrying the factors here are the two omitted Euler factors of an imprimitive character at real part zero. The recent factoring preprints give separate subexponential algorithms. I found no evaluator in those works that supplies the required measurements with cost polynomial in the input length. [Exact RH statements](https://math.mit.edu/~drew/grh/) · [Reading guide and earlier surveys](bibliography/reading-guide.md)

## Reproduction

The JSON files distinguish product inputs, factor answers, quantized readings and certificates. Source code uses Python 3. The numerical checks need mpmath. Regenerating the input products uses SymPy, and reproducing the figure uses NumPy and Matplotlib. GMP and a C++17 compiler are needed only for rerunning the new primality checks.

```bash
python3 trials.py data/window-cohort.json data/blind-window-certificates.json --verify
python3 verify_study.py --spectra
python3 scalar_phase.py audit
python3 rank_cut.py
python3 small_scalar.py
```

The first command verifies the entire 34-product blind window experiment without loading any answer file. The next two recompute the large readings independently from the saved factors at 1,240-bit working precision and verify the decoder. The final command evaluates the small real readings from the modulus alone and checks them against the answer key afterward. The results are in [the scalar audit](data/scalar-audit.json) and [the complex audit](data/audit-summary.json).

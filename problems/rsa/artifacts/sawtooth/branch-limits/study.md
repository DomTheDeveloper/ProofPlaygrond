# Which way the sawtooth turns

This release studies one ordinary binary-search decision in a model of full-width products. The larger factor has the true leading bits 111. Its fourth bit compares it with 15 times 2 to the power 1020. Two new pairs of deliberately constructed integer examples test which shared observations determine that bit.

## What is measured

Normalize each factor by S = 2^1024, call the larger size Q, and write z = N/S². In the size model a full-width product satisfies z ≥ 1/2. The parent is 7/8 ≤ Q < 1 and the dividing value is c = 15/16. Each reported accuracy is conditional on that parent. Giving the generating group to the ideal observer yields accuracy 0.8098932935. Making the generating group unknown yields 0.7392463861. These are properties of a continuous probability experiment. The discrete integer N uniquely specifies its prime factorization.

For the two-separated-band group the optimum reaches 0.8996353631. The best single threshold on z reaches 0.7273597169, even allowing either orientation and constant decisions. The model is integrated exactly on affine pieces up to numerical rounding. An independent dyadic rectangle calculation encloses both optima.

The files model.json and enclosures.json contain the calculated values and rigorous outer bounds. The file information.json bounds the conditional information in this turn using binary entropy. For each dyadic product bin the concavity of binary entropy bounds the entropy integral. Jensen's inequality bounds the integral from above. The chord joining the two extreme bin probabilities bounds it from below. All bounds are outward rounded with Arb.

The prior entropy of this ordinary factor bit is 0.99721 bits among products in the parent. The product size reduces it to 0.76369 bits, and giving both product size and group reduces it to 0.48398 bits. The corresponding information gains, in that observation order, are about 0.23352 and 0.27971 bits. These quantities concern the continuous size model on this one true parent.

The file observed.json reports counts for the 4,000 original and 5,000 separate archived products. Filtering to the true prefix leaves 1,978 and 2,433 products. Each saved learned estimate came from the previous archive. The new calculations that use the true generator settings describe an ideal observer.

## Model specification

Within each group, select a band [s,t] with probability w, draw its designated factor uniformly there, and draw the other factor independently and uniformly from [1/2,1]. Keep the selected component fixed while resampling the factors until the product has full width. This order preserves the mixture weights across accepted products. The rectangle's accepted area is t − s − (1/2) log(t/s). The two orientations of the larger factor both contribute after sorting.

The source weights are in thousandths. All interval endpoints below are in units of 1/2048.

| Group | First weight and band | Second weight and band |
|---|---|---|
| A, narrow and broader mixture | 790, [1465,1513] | 210, [1391,1778] |
| B, unrestricted | 1000, [1024,2048] | |
| C, wider | 1000, [1642,1791] | |
| D, narrow | 1000, [1457,1511] | |
| E, separated | 675, [1298,1347] | 325, [1813,1851] |

Given z and a half interval [l,u] for Q, each rectangle contributes its weight divided by its accepted area times the sum of two log lengths. The first is the log length of the intersection of [l,u], [√z,1] and [s,t]. The second uses [z/t,z/s] in place of [s,t]. An empty intersection has log length zero. This follows from the Jacobian dP dQ = dz dQ/Q. Endpoints have measure zero.

On a region in log z in which the endpoint ordering is fixed, each unnormalized side mass has the form A + B log z. The only additional boundaries needed for unrestricted choice of direction are the roots at which the two masses become equal. The maximum attainable probability is the integral of the larger side mass divided by the total eligible mass. The best one-threshold rule maximizes its two correctly classified integrals over the cutoff and its orientation. The derivative of the left-then-right rule's objective is left mass minus right mass.

At a given z let d_g be the joint left mass minus the joint right mass for group g, including its source weight. The increase in correct classification mass after revealing group identity is exactly the smaller of the sum of positive d_g and the sum of the magnitudes of negative d_g. To prove it, decompose each pair into a common mass and its positive and negative excesses, then subtract the pooled maximum from the sum of group maxima. The same count identity for any finite list is checked in Lean. The contributions in model.json allocate the gain to groups by comparing with the group-blind optimal rule.

The independent checker uses none of the computed crossover points. On each dyadic z bin it integrates the area of each class using rectangles cut by xy = z. A constant decision throughout the bin gives an attainable lower bound. Monotone endpoints bound the possible improvement of switching within the bin. For a single global threshold, the derivative bounds the change of the classification objective throughout a bin. Adaptive subdivision and outward-rounded Arb arithmetic enclose the optima.

## Deeper upper parents in the unrestricted model

For a true parent [a,b] with a ≥ √ζ, ζ = 1/2 and c = (a+b)/2, the normalized larger factor is log-uniform on [max(a,√z),b] given z. The two half probabilities tie at z = c⁴/b². Integrating the two misclassified regions gives error probability

    [c² − c⁴/b² − 2ζ log(b/c)] / [b² − a² − 2ζ log(b/a)].

For the all-ones parents with b = 1 and width h, the best success probability is 1/2 + 5h/8 + O(h²) as h tends to zero. The output model.json includes the values through the 128th factor bit. The calculation assumes continuous factors throughout. In particular the parity of actual integer primes adds information absent from that model.

## Mixture-weight law

For the two separated bands in the table, let [s,t] be the lower band, [u,v] the upper band, and w the lower component weight. If A denotes accepted area, define h₁ = log(t/s)/A(s,t) and h₂ = log(v/u)/A(u,v). An earlier right-favoring interval exists precisely when w > h₂/(h₁+h₂), for 0 < w < 1. At equality there is a tie on the entire interval [ct,s]. The threshold is approximately 0.26968568815026.

With T = (1−w)A(s,t)h₂/w, the two endpoints are z₁ = c√(st) exp(T/2) and z₂ = t exp(−T). Their invariant is z₁² z₂ = c² s t². The third crossing z₃ = c√(uv) is constant. These statements use the specific geometric separation inequalities checked in two_band_law.py. That program checks six mixture weights against a separate calculation by piecewise integration. The PDF gives the signed-density derivation. Lean checks the cleared-denominator algebra for the invariant.

## The two integer examples

The file integers-and-paths.txt gives the side-by-side exact integers and all four complete sequences of 1,023 decisions. The files separated.json and band.json contain all four complete products, their factors, the common integer square-root floors, and the primes defining the exact neighboring tips. Each matched pair differs in exactly one public bit. In band.json both ordered smaller factors belong to the disclosed narrow generator's band.

The examples use the identity p(q + bh) − (p + ah)q = h(bp − aq). The forward search considered four linear forms in one variable and retained a pair only after testing the public XOR and the two integer square roots. Primality was then proved. The release certifies these fixed examples and makes no frequency claim about them.

## Replay

The analytic size calculation uses Python 3.11 or newer. The integer verifier uses only the standard library.

```sh
python3 -B size_limits.py
python3 -B two_band_law.py
python3 -B verify_fixed.py
```

The independent enclosure program requires python-flint. It was run with python-flint 0.9.0 and 180-bit Arb precision. Its reported decimal bounds have been rounded outward.

```sh
python3 -B certify_limits.py
python3 -B information.py
```

The labeled-data check takes the two previously released archives as inputs. The check verifies the original prediction manifest and the join to the earlier frozen-score counts. It tests the narrow model direction again by an exact integer inequality. No model is refitted.

```sh
python3 -B archived_cases.py /path/to/Factor-band-experiment.zip /path/to/Sawtooth-2048-evidence.zip
```

[Factor-band-experiment.zip](https://chatgpt.com/library?file_id=libfile_fde3_f-aa0828c5c5848191aed0a44834cc6384_159a5c4b7628819190c5ee73172f29d9&account_id=personal) · [Earlier sawtooth evidence](https://chatgpt.com/library?file_id=libfile_fde3_f-23fe3e2747148191bdf67f5d14dc118d_159a5c4b7628819190c5ee73172f29d9&account_id=personal)

The Lean file checks the generic cross-product identity, the residue obstruction modulo three, the implication from common observations, the exact gain from revealing a group on arbitrary lists of counts, and the instantiated width, XOR, square-root, tip and band inequalities. It uses the core library of Lean 4.33.1. The continuous integration and primality certificates have their own independent verifiers.

```sh
lean -j1 ToothLimit.lean
```

For each of fourteen 1,024-bit primes the included checker verifies a PARI ECPP certificate using checked affine inverses and Lucas certificates for the terminal primes. Every odd number strictly inside a certified prime gap has an independently tested compositeness witness. The file verification.txt records the checks. SHA256SUMS lists the files in this bundle.

## Related sources

- The larger-prime rows and their tip sequence are defined by [OEIS A339116](https://oeis.org/A339116) and [OEIS A006094](https://oeis.org/A006094).
- M. D. Springer and W. E. Thompson, “The Distribution of Products of Independent Random Variables,” SIAM Journal on Applied Mathematics, 1966. [Paper](https://www.ime.usp.br/~jmstern/wp-content/uploads/2020/11/Springer1966.pdf)
- Y. Vardi, “Multiplicative censoring, renewal processes, deconvolution and decreasing density,” Biometrika, 1989. [Paper](https://doi.org/10.1093/biomet/76.4.751)
- J. Johannes and M. Siebel, “Linear Functional Estimation under Multiplicative Measurement Error with Unknown Error Distribution,” November 2026 preprint. The paper studies estimation of distributional quantities from noisy products using Mellin inversion. [Preprint](https://arxiv.org/abs/2611.12516)
- The Bayes decision rule under equal misclassification costs chooses the larger conditional class probability. [Carnegie Mellon lecture notes](https://web2.qatar.cmu.edu/~gdicaro/10315-Fall19/lectures/315-F19-3-BayesAndProbabilisticModeling.pdf)
- Numerical and integer proofs use [FLINT ball arithmetic](https://flintlib.org/doc/guide/types/ball-arithmetic.html), [PARI prime certificates](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#primecert), and [Lean finite residue arithmetic](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Fin/Basic.html).

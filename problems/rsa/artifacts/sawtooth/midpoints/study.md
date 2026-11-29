# Sawtooth midpoint witnesses and frozen prediction scores

The fixed cut is the fourth most significant bit of the larger prime after the prefix 111. In ordinary prime value it is 15 times 2 to the power 1020. The enclosed report describes the experiments, all formulas and their scope.

## Frozen predictions

On the historical sample, 1,978 of the 4,000 larger primes had prefix 111. The unchanged fitted estimate chose their next bit correctly 1,598 times, compared with 1,192 for the size midpoint. On the separate batch, the counts were 1,969 and 1,477 out of 2,433 eligible examples. The saved point estimates recovered zero exact factors among all 9,000 products. The true prefix selects the evaluation subset. Generator identity was available to the original estimator.

The file frozen-score.json gives denominators, paired wins and losses, results for every anonymous group, and ratio mean absolute errors. To replay from the previously released data, download the original archive and run the following from this directory.

```sh
python3 score_archive.py /path/to/Factor-band-experiment.zip
```

[Factor-band-experiment.zip](https://chatgpt.com/library?file_id=libfile_fde3_f-aa0828c5c5848191aed0a44834cc6384_159a5c4b7628819190c5ee73172f29d9&account_id=personal)

The SHA-256 digest of that input is `2b8f6db3d8f01607a4f1a260cc67a359d83ec61534599e0709da390514aa0b82`. The scorer verifies the archive's prediction manifest, joins predictions to disclosed factor labels by product and generator, then scores the historical decimal medians using rational arithmetic. For the separate batch, neighboring correctly rounded decimal values enclose the exponential of each frozen binary64 log-ratio forecast. All classifications and exact-hit counts agreed throughout each enclosure.

## Constructed examples

The file numbers.txt gives the four full-width products, their ordered factors, and the two consecutive tooth-tip values. The file paths.txt records all four truth-labeled binary searches. At each step, the lower half is 0 and the upper half is 1. The known most significant bit is omitted from the decision strings. In the JSON, the word narrow refers to the pair with the same tooth tips. The word wide refers to the pair whose larger factors differ by 5/64 of the full scale. These example names describe the constructed pair and are separate from the historical generator names.

The file witnesses.json also records the two signed exponent words modulo 2 to the power 510 for each pair. A sign of 1 in the sign/exponent pair means multiplication by −1. The complete factorizations of the four examples were known at construction. The two examples within each pair share no prime factor.

## Replay

The fixed-data checker uses Python 3.10 or later and only the standard library.

```sh
python3 -B verify.py
```

It checks the public bit flips, factor ordering, residues, signed exponents, all 4,092 midpoint decisions, the shared strict tooth bracket, and compositeness of every intervening odd integer. It independently verifies all 11 PARI elliptic-curve primality certificates using affine arithmetic with checked inverses and Lucas certificates for the terminal primes. The finite-word checks enumerate every ordered input at widths 1 through 10. The logs are in verification.txt and lean-check.txt.

To check the 24 Lean declarations with Lean 4.33.1, run the following command.

```sh
lean -j1 MidpointWitness.lean
```

Lean uses its core library. The file proves the cross-product identity, the implication from indistinguishable observations, the bitwise implication off a single XOR bit, the orbit comparison inequality, and concrete numerical claims about both pairs. The concrete inequalities and bit statements are checked by kernel reduction. The primality proof and the full entropy argument are presented separately. SHA256SUMS lists the digests of the files in the bundle.

## Sources

- The prime rows and their tips are recorded in [A339116](https://oeis.org/A339116) and [A006094](https://oeis.org/A006094).
- The extremal finite sums involve the [Jacobsthal numbers](https://oeis.org/A001045).
- Vardi treats estimation of a distribution under multiplication by a uniform random variable. [Biometrika, 1989](https://doi.org/10.1093/biomet/76.4.751)
- Sobolewski and Spiegelhofer study correlations in binary digit sums under fixed additive shifts. [Preprint](https://arxiv.org/abs/2411.07779), [Journal of Number Theory](https://doi.org/10.1016/j.jnt.2025.09.011)
- Chen and Dong study orbit averages of the full tent map. [Paper](https://www.math.nthu.edu.tw/~kchen/papers/ChenDongTentCenter.pdf)
- PARI defines the elliptic-curve certificate format and its order criterion. [PARI documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#primecert)
- The Lean proof uses the public core theorem Nat.testBit_xor. [Lean documentation and source](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Bitwise/Lemmas.html#Nat.testBit_xor)

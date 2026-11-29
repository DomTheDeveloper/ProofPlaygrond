# Carries and reflected Pascal rows

This project proves identities for finite word addition and reproduces the exact counts in the illustrated note. For odd residues written in signed base-5 coordinates, multiplication gives addition of exponents modulo a power of two. Conditional probabilities assume one exponent is uniform at fixed public sum.

## The Lean files

`PascalCarryBridge.lean` imports mathlib's proof of Kummer's theorem. It proves the individual suffix reflection, its sum over digit positions, both Pascal descriptions of the wrapped sector, and the triangular highest-bit count. `SymmetricShift.lean` constructs a bijection between the two observation fibers for any invertible permutation. Reversing a translation therefore preserves the entire histogram. The classification of binary XOR laws follows by combining that symmetry with the highest-bit count, as proved on page one of the note.

`BinaryMidpoint.lean` uses only Lean's core library. It proves that simultaneously flipping the two high bits preserves both observables, constructs the fixed-XOR ambiguity at every width, bounds prediction success for unevenly weighted pairs, and proves the fold between successive bit positions. The agreement probabilities from high to low are successive iterates of the tent map u ↦ 2 min(u, 1−u).

With Lean installed, run the following from the extracted directory.

~~~sh
lake exe cache get Mathlib/Data/Nat/Choose/Factorization.lean
python3 check_proofs.py
python3 verify.py --output reproduced.json
~~~

The lockfile pins mathlib. The sequential checker runs Lean on the three sources and prints the foundational axioms of every public theorem. The audit in `results/axioms.txt` records the 18 public declarations. The same sources also define a standard Lake project. Python uses its standard library and the checks require enabled assertions (the default). It independently calculates binomial coefficients and their valuations for small words, exhaustively checks full binary histograms, and uses integer polynomial coefficients for the 510-bit example. The entry at index k in `full_width.counts` is the exact number of inputs with k carries. Divide by 2^510 to obtain its probability.

## Exact totals

| Prime radix | Word lengths | Public sums | Ordered (T, x) cases |
| --- | --- | ---: | ---: |
| 2 | 1 through 8 | 510 | 87,380 |
| 3 | 1 through 5 | 363 | 66,429 |
| 5 | 1 through 3 | 155 | 16,275 |
| 7 | 1 through 2 | 56 | 2,450 |
| All | 18 lengths across four radices | 1,084 | 172,534 |

For modulus 16, the carry histogram for sum 5 is 4, 6, 2, 4. The histogram for sum 9 is 4, 2, 6, 4. The two sums nevertheless have exactly the same full XOR distribution. For sum 7 all 16 possibilities have XOR 7, and eight place the larger exponent in each half.

The 510-bit example fixes the alternating public word T = (2^510 − 1)/3. Conditional on this T the mode is 254, with probability about 0.0216365893053. Both the minimum zero and the maximum 509 have probability 2^(−255). The note independently describes what the 95% result in the earlier checkpoint experiment scored.

## Primary sources

- Eric Rowland's digit-matrix formula for Pascal-row valuation histograms. [Paper](https://arxiv.org/abs/1704.05872)
- Mihai Prunescu's triangular symmetries of ordinary Pascal valuations. [Paper](https://home.mathematik.uni-freiburg.de/prunescu/binomsym.pdf)
- Bartosz Sobolewski and Lukas Spiegelhofer on fixed-translation correlations of binary digit sums. [Paper](https://arxiv.org/abs/2411.07779)
- Mathlib's Kummer and Lucas proofs in the pinned revision. [Kummer](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Factorization.lean) and [Lucas](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Lucas.lean)
- OEIS records the Pascal valuation triangle, the exponent of two, and the semiprime row ordering. [A065040](https://oeis.org/A065040), [A007814](https://oeis.org/A007814), [A339116](https://oeis.org/A339116)

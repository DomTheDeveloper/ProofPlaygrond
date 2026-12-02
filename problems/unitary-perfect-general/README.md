# Unitary perfect numbers with Mersenne-prime squares

Dom the Developer

**Theorem.** Suppose every odd prime dividing a unitary perfect number occurs once, or occurs exactly twice and is a Mersenne prime. Then the complete list is 6, 60, 90 and 87360. Only 90 has a repeated odd prime factor. The result allows arbitrarily many prime factors and puts no bound on the exponent of 2 or on the Mersenne primes.

[Paper (PDF)](paper.pdf) · [TeX](paper.tex)

Applying Defant's completely additive height to the unitary divisor equation cancels every odd prime that occurs once. When every remaining odd component is a Mersenne-prime square, each height difference must vanish. That equality forces a chain of distinct primes above each squared prime. The chains are disjoint and can be contracted simultaneously without changing the unitary divisor ratio. Graham's classification of numbers with squarefree odd part then finishes the proof.

The argument for the unrestricted Erdős problem still lacks a bound on the exponent of 2. Wall's example contains the component 625, which supplies a positive height difference.

## Lower bound when 3 is absent

A separate exact-integer certificate shows that a unitary perfect number coprime to 3 must contain at least **3,501 odd primes to exponent exactly one**, and must exceed $10^{16336}$. The bound applies with arbitrary odd prime exponents. [Proof and certificate description](three-free.md) · [Run the Python verifier](three_free_singletons.py)

## Formal verification

The Lean modules below verify the height construction, prime forcing and product identities. The final application of Graham's classification and the assembly of the component lists are given in the paper. The complete classification has a mathematical proof; the bundled Lean files verify the indicated parts.

- [PrimeHeight.lean](PrimeHeight.lean) constructs the additive height, proves its successor rule and bounds each integer by a power of two.
- [HeightObstruction.lean](HeightObstruction.lean) gives the composite size obstruction.
- [GeneralBalance.lean](GeneralBalance.lean) proves the height identity for an arbitrary finite list and equality for each Mersenne square.
- [ChainBalance.lean](ChainBalance.lean) proves exact telescoping of the divisor ratios.
- [MersenneChain.lean](MersenneChain.lean) proves primality of every interior chain entry from the equality case of the height bound.
- [ChainSupport.lean](ChainSupport.lean) identifies the base from any shared chain entry and proves the prime-divisibility rule.
- [SquarefreeTail.lean](SquarefreeTail.lean) shows uniqueness of the squarefree completion of a fixed ratio.

The companion [Mersenne-power lemma](MersennePowers.lean) also gives nonnegative height change for $q^e$ when $q$ is a Mersenne prime and $2e\le q+1$. The [fixed-count bound](FixedCount.lean) and the [unrestricted integer splitting family](SplitFamily.lean) distinguish count-dependent finiteness from the uniform bound needed for Erdős #1052.

To check the files inside a Lean project using Lean 4.35.0 and mathlib, copy them into a directory and run the following there.

```sh
set -e
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for name in PrimeHeight ChainBalance HeightObstruction GeneralBalance MersenneChain MersennePowers ChainSupport SquarefreeTail FixedCount SplitFamily; do
  lake env lean -o "$name.olean" "$name.lean"
done
python three_free_singletons.py
```

## Sources

- [Colin Defant, An Arithmetic Function Arising from the Dedekind ψ Function (2017)](https://www.math.okayama-u.ac.jp/mjou/mjou59/_06_Defant.pdf)
- [S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part (1989)](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf)
- [Erdős problem 1052 and historical prize](https://www.erdosproblems.com/1052)

# Public candidate covers for semiprime factor recovery

Dom the Developer · December 3, 2026

Each solver generates its candidates from the integer $N=pq$ and fixed public settings. An exact division or multiplication verifies a proposed factor. Each bounded search can also report that its candidate set is exhausted. [Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean theorem audit](../../lean/projects/antiprime-probability/PublicCoverAudit.lean)

## Four searches

| Search | When it recovers a factor | Cost |
| --- | --- | --- |
| Factor-sum interval | The interval contains $p+q$. Matches of modular powers produce possible sums and an integer square test checks the roots. | For $W$ consecutive sums and a unit of order $o$, the work is $\widetilde O(\sqrt W+W/o)$. The default base 2 has adequate order for the default window of `bit_length(N)²` on odd semiprimes with distinct factors. |
| Weighted midpoint | Take $x$ to be the first integer at or above $\sqrt{8N}$. For odd primes, $x=p+2q$ exactly when $(p-2q-1)^2<8q$. | One midpoint, two integer square roots and at most one gcd. |
| Geometric affine family | If $N=(256^{2d}u+1)(257^{2d}u+1)$ for integers $1\le d\le 49$ and $u\ge1$, the search recovers a proper divisor. The solver generates the candidate indices. | One integer square root and at most 49 divisor candidates. The paper proves that this family contains infinitely many balanced semiprimes. |
| Sparse binary offsets | The two offset lists cover an integer having a common prime factor with $N$. This includes proper multiples of either factor. | For $k$ allowed positions and fixed support budget $h$, each list has at most $O((k+1)^{\lceil h/2\rceil})$ entries. Fast polynomial evaluation is quasi-linear in the combined list length, up to bit-length costs. |

Here Õ suppresses logarithms of the search length and polynomial factors in the input bit length. The interval solver defaults to the first integer at or above $2\sqrt N$. Use `--low` and `--count` for an explicit interval, `--adaptive` for successive windows of doubling length, or `--complete` to extend those windows through a universal upper bound. A complete interval can have length exponential in the input bit length.

## Run the examples

Use Python 3. The sparse solver also needs a C++17 compiler, GMP headers and the GMP and GMP C++ libraries. Run the following in this paper directory.

```sh
python3 sum_window.py 221
python3 affine_cover.py 20099 --mode weighted
python3 affine_cover.py 75421321857157 --mode geometric
c++ -O3 -std=c++17 ../general-sieves/block_sieve.cpp -lgmpxx -lgmp -o block_sieve
python3 public_sparse.py 221 2 --binary ./block_sieve
```

The examples recover $221=13\cdot 17$, $20099=101\cdot 199$, and $75421321857157=8650753\cdot 8718469$. Omitting `--mode` runs the weighted midpoint followed by the geometric candidate list if needed. The second positional argument to `public_sparse.py` sets the support budget and defaults to 2.

## Certified controls

```sh
python3 sum_controls.py
python3 affine_controls.py
python3 sparse_controls.py positive --binary ./block_sieve
python3 sparse_controls.py negative --binary ./block_sieve
```

The sum control includes a 4,096-bit semiprime whose factor sum lies 252,299 steps above the first candidate. The affine controls independently certify positive 4,096-bit examples for both decoders. Each sparse control sends only its 4,096-bit product and the fixed budget 2 to the solver. The positive case hits a list sum. The negative case certifies that no list sum can contain either factor as a divisor. Each sparse control generates 2,047 rows and 2,047 columns.

## Count the weighted family

`python3 count_family.py 42 --verify` enumerates the specified prime-pair window and checks every doubled midpoint. It finds 1,308,009 distinct 42-bit semiprimes. The enumerator uses space proportional to the upper prime bound, so it is intended for reproducing small-width counts. The theorem for arbitrary sufficiently large widths is analytic.

## Lean replay

From the repository root, run the focused verification with the project’s pinned toolchain.

```sh
cd problems/rsa/lean/projects/antiprime-probability
lake exe cache get
bash verify.sh public-covers
```

The Lean development checks the arithmetic recovery identities and the public cover constructions. The paper gives the proofs of the analytic counting and asymptotic cost estimates. [PublicCoverAudit.lean](../../lean/projects/antiprime-probability/PublicCoverAudit.lean)

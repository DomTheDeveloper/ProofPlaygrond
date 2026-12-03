# General sieves for semiprime factor recovery

Dom the Developer · December 3, 2026

The paper classifies every sound sieve for a specified observation and gives exact modular and exponent-test families. Its constructive result recovers a factor by batched gcds when two supplied offset lists cover an integer sharing a prime factor with the input. The product-only algorithm combines Pollard–Strassen blocks with Fermat midpoint tests.

[Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Lean proofs](../../lean/projects/antiprime-probability/) · [C++ source](block_sieve.cpp)

## Run the evaluator

From this directory, build with a C++17 compiler and the GMP development headers and libraries.

```sh
c++ -O3 -std=c++17 block_sieve.cpp -lgmpxx -lgmp -o block_sieve
./block_sieve --self-test
./block_sieve 221
```

The product-only example returns `p=17 q=13` at the first Fermat midpoint. These factors multiply to 221.

| Command | Input and result |
| --- | --- |
| `./block_sieve N` | Adaptive product-only recovery on a promised semiprime. It searches block prefixes and midpoint windows in rounds of increasing size. |
| `./block_sieve --blocks N` | Deterministic Pollard–Strassen recovery on a semiprime, with block width ⌈N^(1/4)⌉. |
| `./block_sieve --sumset N A.csv B.csv` | Searches the sums of two supplied offset lists. All sums must lie in [1,N−1]. A nonunit column gives a proper gcd or requires a scan of that column. |
| `./block_sieve --window N M low high residues.csv` | Searches the supplied residue classes modulo positive M in the inclusive range 1 ≤ low ≤ high < N. This search succeeds precisely when a selected integer has a nontrivial gcd with N. |
| `./block_sieve --trace N L a b` | Runs one bounded-order trace probe for discriminant −3 and the specified quadratic seed a + b√−3. A single fixed seed gives a deterministic outcome. |

The following window contains 13, which is 1 modulo 6. The residue file is an input to this example.

```sh
printf '1\n' > residues.csv
./block_sieve --window 221 6 7 44 residues.csv
```

Expected output:

```text
p=17 q=13 block_width=3 column_gcds=1 leaf_gcds=2
```

For ρ distinct residue classes and K whole quotient positions between the endpoint periods, the window evaluation costs Õ(ρ + √(ρK)), with up to two endpoint periods checked separately. The cost of obtaining a certified window or its residue classes is additional. General sumsets cost Õ(|A|+|B|). For N = pq with q ≤ p, product-only recovery costs Õ(min{√q, 1+(p−q)²/√N}), suppressing logarithms of list sizes and polynomial factors in the bit length of N. The bound is exponential in the bit length on general balanced inputs.

## Reproduce the 4,096-bit controls

```sh
python3 close_4096.py ./block_sieve
python3 sumset_4096.py ./block_sieve
```

The close-factor control sends only N to the executable. The sparse-support control supplies two lists of 128 offsets, covering 16,384 sums. Each script checks the returned factors and verifies their primality certificates.

## Replay the trace comparison

```sh
c++ -O2 -std=c++17 verify_trace.cpp -lgmpxx -lgmp -o verify_trace
./verify_trace
```

The two sweeps compare the scalar trace probe with direct quadratic-ring arithmetic on 63,214 specified draws, including 194 common-multiple resolutions.

## Verify the mathematics

Follow the replay command in the [pinned Lean project](../../lean/projects/antiprime-probability/README.md). The paper gives the analytic proof of the obstruction with stage exponent 1/4 + 1/131072 at every sufficiently large width and separately derives an exponent of 19/72 along an unbounded sequence of balanced inputs.

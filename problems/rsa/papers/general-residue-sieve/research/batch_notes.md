# A complete one-gcd decoder for finite residue streams

Let N≥2 be any integer. Reduce each input term modulo N and discard zero residues. Start A=1. On each retained r compute B=Ar mod N. When B=0, return gcd(A,N) and its complementary quotient. Otherwise set A=B. At the end compute gcd(A,N) and return a split if this gcd exceeds one.

The algorithm uses at most one gcd, at most one modular multiplication per retained term, and a constant number of working residues beyond the cost of generating the input stream. If early saturation occurs, A and r are both nonzero, hence gcd(A,N)<N. If A were invertible, Ar≡0 would imply r≡0. Therefore its gcd is greater than one. If saturation never occurs, A is a nonzero residue, and a finite product of residues modulo N is a unit exactly when every term is a unit. These two facts prove the following equivalence for **all** moduli, including prime powers: this algorithm splits N if and only if at least one input term has a proper nontrivial gcd with N. The factor returned by the aggregate can differ from the gcd of any one term for general N. For distinct-prime products it is always a prime, so one quotient gives the other prime. The bit cost also includes input normalization, modular arithmetic and the generation of the stream.

## Locating the actual terms

The optional balanced product tree stores the normalized terms with every global zero replaced by 1 and pads its leaves with 1 up to a power of two. The root is their product modulo N. If the root is nonzero, one gcd decides the hit. If the root is zero, descend through a zero child while one exists. The zero parent reached at the end has two nonzero children. Taking the gcd with either child gives a proper factor. This requires only one gcd in total.

For a product of two distinct primes, the known prime factor divides a subtree product exactly when it divides some retained leaf beneath it. Remainder tests along one path identify an actual witness in O(log(m+1)) operations for m inputs. To locate all k evidence leaves, visit both children of a positive node and prune subtrees whose products are units at both primes. For k≥1, level j visits at most min(2^j,2k) nodes after the root. The traversal therefore uses O(k(1+log(m/k))) extra remainder queries, on top of O(m) tree construction and storage. The k=0 case ends at the root. Unchanged input indexing includes discarded global zeros. These two search variants are implemented in batch_sieve.py.

## Replays using the previous frozen inputs

The panel used the exact same mathematical products and terms as the previous study. It evaluated a^r−1 for bases 2 through 64 inclusive and all 97 prime exponents up to 512. The one-sided decoder and two-sided criterion were compared on the same sequence. Recovery requires one proper gcd. A strict crossing requires retained values divisible by both hidden primes. Control labels are used for verification after search.

| Previous cohort | Inputs | At least one strict pooled crossing | One-sided pooled split |
|---|---:|---:|---:|
| Earlier small frozen | 66 | 0 | 2 |
| Earlier ordinary SIQS panel | 14 | 0 | 0 |
| Large ordinary controls, 512–16,384 bits | 10 | 0 | 0 |
| Constructed balanced, 571–3,907 bits | 4 | 4 | 4 |

The two extra small splits were 2,717,855,531=50,207·54,133 (base 52) and 2,298,849,809=44,201·52,009 (bases 10,16,57). Each of the four constructed products had exactly two individual base layers exposing a proper gcd, and zero individual layers exhibiting a strict crossing. For product widths 571, 1813, 2918, 3907 the successful base pairs were respectively (42,45), (44,56), (22,52), (23,50). Thus pooling was required for that particular strict crossing but either indicated layer was sufficient for factoring.

On the separate previously studied 166,258-bit product (2^3217−1)(10^49081−1)/9, each of four public bases 2,3,5,10 received the same 6,542 prime exponents as before. Base 2 split it in 3.495 s and base 10 in 8.153 s using one gcd each. Bases 3 and 5 missed. The strict crossing within each individual base had previously missed. The factors have deliberately small local orders.

## A balanced family with exactly one covered side

Five fresh products combine a known Mersenne shape p=2^e−1 with a separately generated Proth prime q=h·2^t+1 of the same bit length. Lucas–Lehmer and Proth congruences certify both primes. Each run takes only N as instance input, with fixed public bases and prime exponents up to ceil(bitlength(N)/2). For both base menus in the table, the aggregate was nonzero with gcd exactly p in every input. This proves **no pooled strict crossing exists anywhere in the whole supplied stream**, while the single final gcd factors the product.

| Product bits | Base menu 2,3,5,10 (s) | Base menu 8,9,25,100 (s) |
|---:|---:|---:|
| 1,042 | .00051 | .00060 |
| 2,558 | .00225 | .00242 |
| 4,406 | .00673 | .01012 |
| 8,846 | .03397 | .04127 |
| 19,378 | .19576 | .36743 |

For the second menu the base-8 residue at exponent e is a proper nonzero multiple of p that differs from p itself; this is checked individually. In the first menu, 2^e−1 is literally the deliberately embedded factor. On the largest input, the Proth search after the small-prime presieve took 30.90 seconds and independent verification of both primalities took .371 seconds. These products demonstrate strict separation of criteria and the input distribution deliberately favors the one-sided order probe. Direct recognition of the known Mersenne shape is also possible.

## Reproduce

The primary decoder and exhaustive checks use Python integers. Timings used python-flint for generation and modular arithmetic. The asymmetric-family generator requires python-flint. The inputs file contains the original product hex and verification labels; batch_results.json includes its SHA-256.

```sh
python batch_benchmark.py --output my_batch_results.json
python batch_large_replay.py
python batch_asymmetric.py --out my_asymmetric.json
python batch_verify.py
```

The benchmark checks 18,724 streams on four distinct-prime products, including all evidence positions, empty streams, modular zeros, signed representatives, units and saturation. The independent verification checks a further 112,847 streams on every integer modulus from 2 through 48 and verifies the five asymmetric prime pairs and the alternative base menu.

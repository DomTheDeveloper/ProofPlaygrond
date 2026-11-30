# Index-map verification

This standard-library Python program accompanies [One Product, Many Characters](../../papers/index-map/). It verifies finite instances of the proved identities and retains the exact inputs. It does not use supplied factors in the public index lookup, and it does not implement a general factoring algorithm.

From the repository root:

```sh
python3 problems/rsa/code/index-map/verify.py
```

The default destination is [`artifacts/index-map/`](../../artifacts/index-map/). Use `--output /path/to/directory` to keep a separate replay. Python 3.10 or newer on Linux is sufficient; there are no third-party dependencies. Do not run Python with `-O`, which disables the assertions that constitute these finite checks.

## What is checked

| Workload | Exact scope |
| --- | --- |
| Primitive-root indices | The supplied roots `(7,3)`, `(11,2)`, `(13,2)`, `(31,3)`, `(101,2)` exhaust each nonzero residue exactly once. |
| Index identity | All **11,180** ordered pairs of nonzero residues across those five fields. |
| Character identities | All **98,608** combinations of a residue pair and an order dividing the group order, including the trivial character; **87,428** are nontrivial. Each case checks both exponent addition modulo the character order and the corresponding finite-field power identity. |
| Fresh semiprime cohort | **3,000 distinct products**, each of two distinct primes; 600 products per modulus. Inputs are the first 3,000 lexicographic prime pairs in `[103,4093]`, assigned in consecutive blocks. The maximum input length is **19 bits**. This is a small algebra check, with no performance inference about balanced RSA-sized inputs. |
| Local ambiguity | For index sum 10 modulo 30: **30 ordered pairs**, **16 unordered pairs**, and **28 ordered pairs with unequal entries**. Distinct primes can have equal indices. |
| General unit fibers | Every unit product bucket for every modulus `2 <= m <= 200`: **12,231 buckets** and **1,160,877 ordered pairs**, including **604,220** pairs at the 153 composite moduli. Each unit first coordinate has its unique inverse-determined partner. |
| Counterexamples | `f(n)=(n+1) mod 5` fails multiplicativity at `2*7`; Fibonacci numbers fail it at `2*3`. The functions are evaluated by the verifier. |
| Elliptic-curve illustration | The explicit doubling calculation below, including exhaustive local point counts and point-order checks. |

The 3,000-product cohort is a new, fully specified computation. The unprovided historical run described in the initial draft is not claimed to have been reproduced. The universal statements are established by the proofs in the paper, not by the number of checks.

## A concrete elliptic-curve split

Take `N=91`, the curve `y^2=x^3+2x+1`, and the point `P=(0,1)`. Its discriminant is `-944`, coprime to 91. Affine doubling gives

```text
2P = (1,89)
4P = (28,13)
```

The next doubling requires inversion of `2*13=26` modulo 91. It fails, and `gcd(26,91)=13` gives a factor. The local curve and point orders are 5 modulo 7 and 8 modulo 13. Consequently scalar 8 annihilates only the second local point.

The full projective group has `5*8=40` elements by CRT. Direct enumeration gives 28 affine solutions modulo 91; appending only one point at infinity gives 29, which omits the 11 mixed CRT components in which one local point is infinity. The verifier checks those distinct counts explicitly.

This is a hand-selected arithmetic illustration. Scalar 8 is not the standard `lcm(1,...,8)=840` stage-one exponent. The verifier does not infer an ECM success rate or runtime from this example. The point groups involved are abelian.

## Cost and measurements

The receipt uses the tuple

`(T_build, T_setup, T_online, T_verify, S_index, S_peak)`.

Let `b=bit_length(N)`, `k=bit_length(ell)`, and let `t` be the number of requested character orders. The asymptotic estimates use a random-access RAM, charging integer arithmetic and data reads by schoolbook bit operations. A validated table from a supplied primitive root needs `O(ell*k^2)` build work and `O(ell*k)` packed bits; root discovery is not hidden in that estimate. The program validates its five fixed roots by exhausting their cycles. For one input, reduction `N mod ell` costs at most `O(b*k)` bit operations, the indexed read costs `O(k)`, and emitting `t` order projections has the conservative bound `O(t*k^2)`. Verifying a supplied index by modular exponentiation costs `O(k^3)` with schoolbook arithmetic. Python objects have additional storage overhead, measured separately.

For `Q` queries sharing the same tables, the first query costs

`T_build + T_setup + T_online + T_verify`,

and the average cost per query is

`T_build/Q + T_setup + T_online + T_verify`.

The JSON receipt records the actual single-run build, remainder reduction, lookup, and verification times, plus input generation. The very small lookup timing includes Python loop and result-list costs. It is not a stable microbenchmark and is not an estimate for large discrete logarithms. The general-modulus verification constructs every inverse-parametrized fiber; its runtime is separate from the public lookup.

Storage records distinguish serialized table bytes, reachable Python object sizes, a separate `tracemalloc` build/query pass, and the process-wide peak RSS. The memory pass is separate so tracing does not distort the recorded timing phases. Peak RSS includes the verifier and generated cohort. Input CSV bytes are recorded as evidence storage; the CSV is not consulted by the public lookup. CPU model, Python version, operating system, one-worker execution, source hashes, data hashes, and exact file byte counts appear in the receipt.

All bounds are stated estimates for the algorithms described here. All elapsed times and byte counts in the receipt are measurements of this finite run. There is no constant-time claim for reading an unbounded integer `N` and no claim that small-prime discrete-log tables make arbitrary large-prime discrete logs inexpensive.

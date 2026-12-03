# Square-collision counts on the RSA challenge integers

By Dom the Developer.

The default evaluator in [PR #341](https://github.com/DomTheDeveloper/math/pull/341) reached its search limit on all 54 distinct moduli in the conventional RSA-number catalog. RSA-280 was tried first, followed by the other 27 official entries in the repository challenge file, then the remaining historical entries. The run used only the modulus and the default parameters. The 54 calls took 47.29 seconds in total on the test machine. Each excluded all odd divisors through 44,739,289 and the first 512 consecutive integer midpoints. The catalog includes the historical RSA-129 puzzle. The CSV gives the full modulus, elapsed time and interval measurements for each call. A separate call to the existing FLINT full-factorization backend on the historical RSA-100 used four FLINT threads and reached its 900-second wall-clock limit without returning a count or a factor. The 47.29-second total covers the bounded calls only.

[Run records](challenge-runs.csv) · [Original RSA Challenge announcement](https://www.ontko.com/pub/rayo/primes/rsa_fact.html) · [Public modulus catalog](https://gist.github.com/tkoz0/8d959ad54f4cae62beefcbf0addfa32d)

## RSA-280 midpoint exclusion

Let N be RSA-280, A₀ its ceiling square root, and A=(p+q)/2 for its two odd prime factors. The integer A²−N must be a square. Therefore it must also be a square modulo every tested prime. Two independent computations excluded **every** integer center from A₀ through A₀+2³⁶−1.

| All integer centers tested, using N alone | Survivors |
| --- | ---: |
| Initial interval | 68,719,476,736 |
| Tests for primes 5 through 19 | 1,239,540,597 |
| Tests through 163 | 3 |
| Tests through 167 | 0 |

The Python verifier builds sets of squares modulo the primes. The independent C++ verifier computes the image of (u+N/u)/2 over nonzero residues. Both verify the full interval. The archived C++ all-centers run took about 8.2 seconds. The difference of the factors therefore obeys

$$
q-p\ \ge\ 2\left\lceil\sqrt{(A_0+2^{36})^2-N}\right\rceil
=4823264670728278692037911208465634050217828537232556947115277843714892206164.
$$

The exclusion also decreases the original upper bound on C(N) by 274,877,904,896. These conclusions for this modulus use no assumptions on the lengths or residues of its factors. The [Python output](rsa280-prefix.json) contains the exact upper bound. The [independent output](rsa280-window-all-centers.txt) gives counts at each prime.

## Why the remaining interval is hard

The original decimal challenge generator selected p and q both congruent to 2 modulo 3. Hence C=(2p−1)(2q−1) is divisible by 9. Combined with the public low three bits, this gives C ≡ 9 (mod 72) for RSA-280. The generator documentation describes the primes as approximately the same length. The interval calculations use the measured divisor lower bound and make no assumption of equal decimal lengths.

For an odd prime ℓ not dividing N, the admissible midpoint residues are the image of u ↦ (u+N/u)/2. Pair u with N/u. There are ℓ−1 nonzero elements and either zero or two fixed points, giving exactly (ℓ−1)/2 or (ℓ+1)/2 admissible classes. The Chinese remainder theorem multiplies the numbers of classes for distinct primes.

Take all 116 primes from 5 through 647. In the progression of possible counts modulo 72, the interval obtained by the default evaluator contains fourteen full periods and part of a fifteenth. If R is the number of admissible classes per period, the number S of integers satisfying all these necessary conditions is between 14R and 15R, with **2⁷⁸¹ < S < 2⁷⁸²**. The same bounds hold after excluding the larger midpoint prefix. These numbers count compatible integers. Only one can equal C(N). This lower bound applies to this set of tests and this interval. The [aggregate certificate](rsa280-local-classes.json) includes the endpoints, period and class counts as exact integers.

## Reproduce

Individual baseline calls use the parent directory's pinned python-flint dependency. Look up the desired decimal argument in the CSV and use the default `collision_count.py` entry point. From this directory:

```sh
python count_local_classes.py
python -m pip install numpy==2.3.5
python -m unittest -v
python certify_midpoint_prefix.py
g++ -O3 -std=c++17 verify_rsa280_window.cpp -lgmpxx -lgmp -o /tmp/rsa280_verify_window
/tmp/rsa280_verify_window --all-centers
```

The Lean modules in the master import closure prove the prime and CRT cardinality formulas, the soundness of a modular exclusion, and the arithmetic gap implication. The two numerical certificate computations run outside Lean. The [master verification record](../../../../../lean/audit/square-collision-challenge-coverage.json) covers all 2,399 public theorems, including 17 added for this study.

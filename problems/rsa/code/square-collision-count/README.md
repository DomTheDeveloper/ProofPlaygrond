# Computing the ordered square-collision count

By Dom the Developer.

For a positive integer N, count every ordered pair of residues x,y whose squares agree modulo N. Include zero and diagonal pairs. Each public evaluator below receives N alone as its mathematical input. Accuracy and resource parameters are public.

## Run

From this directory, use Python 3.12 and install the pinned dependency for the FLINT methods.

```sh
python -m pip install -r requirements.txt
python collision_rows.py 45
python collision_count.py 10760600632891364713 --fermat-steps 0 --max-block-size 32768
python collision_count.py 1065391028429637304909984233055522561112838078083 --method flint-factor
python collision_rows.py 15 --inverse-tolerance 2
```

The four outputs are respectively `189`, `43042402518322643065`, `4261564113718549219639932791556788838765386867061`, and the upper estimate `60`. The exact count for 15 is 45.

| Entry point | Domain | Computation and cost |
| --- | --- | --- |
| `count_rows(N)` | All positive moduli | Write N = 2ᵉm with m odd. Compute the half gcd sum for m and multiply by e·2ᵉ when e > 0. Exactly ⌊m/2⌋ gcds, O(log N) bits of working storage. For e=0 this includes all odd inputs. |
| `count_odd_semiprime(N)` | Two distinct odd primes | Test small primes and bounded Fermat midpoints, then evaluate products of consecutive odd candidates using modular polynomial blocks. Default limits are 512 midpoints and maximum block side 4096. With a sufficient block budget and fixed midpoint budget, fast arithmetic gives worst-case bit cost Õ(N¹ᐟ⁴ log N). |
| `count_odd_semiprime_flint_factor(N)` | Two distinct odd primes | Ask FLINT for the full factorization, validate the two primes and their product, then evaluate the count. Runtime includes the factorization. |
| `estimate_odd_semiprime(N,k)` | Same promise, k ≥ 1 | At most k−1 trial candidates give C ≤ A and k(A−C) < C. Cost is polynomial in k and the input bit length. |
| `count_in_interval(N,lo,hi)` | Same promise, supplied interval | Return the exact count if it belongs to the interval, or None. At most ⌊(hi−lo)/8⌋+1 candidates, each using an integer square root and arithmetic. |

The bounded count raises `BlockBudgetExceeded` on exhaustion. The exception contains `checked_through`, `lower_count` and `upper_count`. Use `--show-interval` to print both endpoints. Once odds through r have been excluded, put s=r+2. After F failed midpoint tests the certified bounds are

$$
4N+1-2(s+\lfloor N/s\rfloor)\ \le C(N)\le\ 4N+1-4(\lceil\sqrt N\rceil+F).
$$

For every accepted semiprime the interval contains the exact count. The block method and its arithmetic cost are described in [block-method.md](block-method.md).

## What Lean proves

For every odd m, the change of variables (x,y) ↦ (x−y,x+y) is invertible. For fixed first coordinate d, the zero-product equation has gcd(d,m) solutions. Pairing opposite rows gives

$$
C(m)=m+2\sum_{d=1}^{\lfloor m/2\rfloor}\gcd(d,m).
$$

The master development also proves the all-modulus row formula, CRT multiplicativity, the prime-power formulas, the block-product gcd test, the precise success condition of bounded Fermat search, the approximation guarantee, and exact recovery inside a supplied interval. For N=pq with p,q distinct odd primes, C=(2p−1)(2q−1). From C, compute S=(4N+1−C)/2 and take the integer square root of S²−4N to recover both factors. These arithmetic operations take polynomial time in the input bit length.

The master audit checked 2,382 public declarations across 164 modules, including 47 new theorems across 13 modules. See the [verification record](../../../../lean/audit/square-collision-count.json). The Lean proofs cover the arithmetic specifications and candidate bounds. The Python and FLINT implementations are exercised separately against direct histograms, checked factor certificates and known exact values. The custom block benchmark uses per-input products. There is no shared precomputed factor table.

## Reproduce the measurements

```sh
python -m unittest -v
python benchmark_collision_count.py --write-counts square-collision-counts-4096.json
python benchmark_flint_factor.py --timeout 60
```

The custom block tests include a 64-bit run with midpoint search disabled. The general factorization tests include five separated synthetic semiprimes from 80 through 160 bits. The two 4096-bit successes used a small prime factor and a bounded gap, respectively. The separated 4096-bit case exhausted its stated budget. Each positive 4096-bit result is supplied as a complete decimal integer. The prime certificates are checked outside the timed calls.

[Public RSA challenge results](challenge-coverage/README.md) · [Block and midpoint results](benchmark-results.txt) · [Full-factorization results](flint-factor-benchmark.txt) · [Full 4096-bit inputs and counts](square-collision-counts-4096.json) · [Master entry point](../../../../lean/Master.lean)

## Paths forward

An estimate within absolute error E suffices to recover C using at most ⌊E/4⌋+1 candidate tests. Consequently a uniform polynomial-time estimator with additive error polynomial in the input bit length would suffice for exact counting and factor recovery on this promise. Relative approximation already has a construction. On the separated 4096-bit fixture the certified interval spanned about 0.018% of its lower endpoint and still had a 4086-bit width. Closing the additive gap on general inputs remains open. The [machine specification](../../../../lean/Research/SquareCollisionAccuracyQuestion.lean) requires a single classical machine and a uniform polynomial error bound.

# Selecting a multiplier from a semiprime

Dom the Developer · 3 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean audit](../../lean/projects/antiprime-probability/WeightSelectionAudit.lean)

Given an odd semiprime $N=pq$ and a multiplier $m$, start at $x=\lceil\sqrt{4mN}\rceil$. If $x^2-4mN=y^2$, a gcd with $(x+y)/2$ can recover a factor. The paper studies how to select $m$ from $N$ and how far to advance $x$ when multipliers are capped.

| Rule | Guarantee |
| --- | --- |
| Round a ratio computed from $N$ | One checkpoint splits a family of $\Theta(2^{2k/3}/k^2)$ distinct products at every sufficiently large bit width $k$. |
| Set $a=\lfloor(N/25)^{1/4}\rfloor$ and $m=a(a+1)$ | Write $p-q=\sqrt{5q}+tq^{1/4}$. On closed subintervals of $-2\sqrt[4]{5}<t<2\sqrt[4]{5}$, the first checkpoint splits every sufficiently large product. Conventional Fermat factoring also succeeds on its first integer half-sum here. |
| Search every $m\le K$ | Let $J_K$ be the smallest splitting offset among permitted multipliers. The maximum of $KJ_K/\sqrt N$ over balanced $k$-bit prime products converges to $1/4$ as $K\to\infty$ with $K=o(2^{(k-1)/2})$. This measures consecutive integer offsets per multiplier. |

## Run the examples

From this directory with Python 3.10 or later, run

```sh
python3 weight_search.py 19177 --method anchor
python3 weight_search.py 12827 --method shell
python3 weight_search.py 17473 --method menu --cap 8 --count 3
python3 weight_search.py 17473 --method menu --cap 8 --count 3 --no-gate
```

The first two commands give $151\times127$ and $127\times101$ at offset zero. The menu finds $173\times101$ with multiplier 2 at offset 1. Filtering the discriminant modulo 6,720 reduces its ten exact square tests to one. The JSON field `pair` is `null` when the chosen search is exhausted.

## Work per input

The rounded selector uses no precomputed index. Setup computes $Q,A,b$ from the input length and one division involving $N$. The search uses one multiplier gcd and at most one weighted checkpoint. When the residual is square, a gcd and an exact division verify the factor pair. With fast integer arithmetic the first answer and subsequent answers on the promised family cost $\widetilde O(k)$ bit operations and use $\widetilde O(k)$ bits of workspace. The Python code is a reference implementation. The exhaustive menu stores $K$ starts and visits up to $KW$ residuals for $W$ consecutive checkpoints per weight. It builds a reusable constant-size table of square residues modulo 6,720 when filtering is enabled.

## Reproduce the checks

```sh
python3 anchor_controls.py
python3 shell_controls.py
python3 menu_controls.py
python3 sharp_controls.py
```

The first two scripts verify primality certificates for constructed 4,096- and 8,192-bit examples, including misses. The third enumerates both families through 42 bits and compares the filtered menu to an unfiltered reference on all balanced 16- and 20-bit prime products. The fourth certifies examples whose normalized minimum depth approaches the sharp constant $1/4$. [Rounded-ratio controls](anchor_controls.py) · [Fourth-root controls](shell_controls.py) · [Enumerations](menu_controls.py) · [Depth controls](sharp_controls.py)

From the repository root, run

```sh
cd problems/rsa/lean/projects/antiprime-probability
bash verify.sh weights
```

Lean checks the arithmetic recovery conditions, the soundness of the modular filter and the real upper bound for capped multipliers. The paper proves the matching asymptotic lower bound on primes, the population estimates and the fourth-root asymptotics.

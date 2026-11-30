# The semiprime atlas solver

`solve(N)` computes the original public atlas profile from an integer `N >= 2`. Its `minus3` entry tests the fixed residue −3 and supplies information about the two factors under the promise that they are distinct primes greater than 3. The result also refines the modulo-3 factor-sum chart and supplies two public catalogue records. Earlier catalogue IDs retain their order.

From this directory, run `python geniustree.py 91` for the full JSON profile, or call the same entry point from Python.

```python
from geniustree import solve

profile = solve(91)
observation = profile["minus3"]
print(observation["representations"])   # [(9, 1), (6, 5)]
print(observation["factor_pair"])       # (7, 13)
print(profile["unit_charts"]["3"]["possible_sum_residues_under_semiprime_promise"])  # [2]
```

| Input | Evidence | Possible values of (p + q) mod 3 under the promise |
| --- | --- | --- |
| 91 | Two norm representations. Their determinant has gcd 13 with 91. | 2 |
| 55 | The complete norm sector is empty. | 1 |
| 35 | The product is 2 modulo 3. | 0 |
| 52,891 with zero norm blocks | The bounded tests give no witness. | 1 or 2 |

The standard-library tangent-line search visits up to 256 blocks by default. Set `minus3_blocks=None` or pass `--minus3-all` to cover the entire sector. Set `minus3_blocks=k` or pass `--minus3-blocks k` for a different cap. The scan records the number of blocks visited, the size of the full grid and whether it finished. A partial scan can certify a positive result. An empty partial scan with no other certificate returns `unknown`. When available, a previously found small divisor or a nonidentity cube root of unity can settle the promised residue class.

For the paper’s lattice search, pass `minus3_multiplicity=m` or `--minus3-multiplicity m` with SymPy installed. The cap counts top-level blocks. The lattice engine can subdivide each block and reports the number of reductions. For fixed m the full-search exponent is (m+1)/(4m+2). The fourth-root theorem chooses m growing with log N. The sixth-root reductions in the paper have separate input assumptions.

The `under_semiprime_promise` fields describe the factors only under the stated promise. The solver accepts other integers and reports `outside_domain` when it can disprove the promise. A returned `factor_pair` is a verified proper split. A returned `sqrt_minus3_mod_N` is an explicit modular square root. The branch and cost are recorded even when the solver returns `unknown`.

Run `python check_minus3.py` with SymPy to verify the two backends, all pairs of distinct primes between 5 and 511, and the public CLI’s underlying API. [Paper](../../papers/eisenstein-arcs/paper.pdf) · [Reproduction and raw results](eisenstein/README.md)

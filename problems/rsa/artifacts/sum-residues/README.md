# Factor-sum and factor-gap residues

For each of the 75 pairs of an auxiliary prime and a product residue, the CSV gives every possible sum, gap, squared sum and half-sum of an ordered local factor pair. The primes are 3, 5, 7, 11, 13, 17 and 19. All tests use generated inputs. [Residues CSV](residues.csv) · [Proof and measurements](../../papers/sum-residues/paper.pdf) · [The solver](../../code/atlas-maps/geniustree.py)

| File | Contents |
| --- | --- |
| [residues.csv](residues.csv) | One row per $(\ell,r)$, including $r=0$. Space-separated entries are increasing least nonnegative representatives. The half-sum is $(u+v)2^{-1}\bmod\ell$. The gap is $u-v$, so both signs occur over all local pairs. |
| [quadratic-residues.bin](quadratic-residues.bin) | 13 bytes. In ascending prime order, each field takes $\lceil\ell/8\rceil$ little-endian bytes. Bit $j$ in a field tests whether $j$ is a square, including zero. |
| [costs.csv](costs.csv) | Build, per-input setup, online, verification, index and peak bounds for every added mathematical procedure and comparison. |
| [benchmark.json](benchmark.json) | Three rotated timing rounds with raw first costs, per-input setup/online/verification means, amortization and workload-specific payback estimates. Separate Python allocation runs include lazy table growth. |
| [version-comparison.json](version-comparison.json) | Measurements of the 6,720-position wheel with distinct keys and one reused key, and complete solver timings with checksum verification. Includes baseline source hashes. |
| [verification.json](verification.json) | Exhaustive checks of local fields and the wheel, independent scalar window checks and historical search traces. |
| [atlas-replay.json](atlas-replay.json) | Counts, timings, memory and uncompressed SHA-256 from regenerating the companion A–F equation catalog. |

An inverse-free membership test for a candidate sum $s$ checks whether $s^2-4r$ is a square modulo $\ell$. The gap list uses the sum test at $-r$. For $r\ne0$, the two normalized squared-sum templates are determined by the sign of the quadratic character of $r$. The complete templates and their cardinalities appear in the paper. In particular, if $N\equiv2,3\bmod5$, the true squared sum equals $2N\bmod5$.

The CSV describes the full local product equation, including $(0,0)$ in a zero bucket. For distinct primes and $\ell\mid N$, one true factor equals $\ell$ and the other is nonzero modulo $\ell$. The second base-$\ell$ digit $\lfloor(N\bmod\ell^2)/\ell\rfloor$ gives the exact sum residue. The solver also computes the oriented gap using the comparison of $N$ with $\ell^2$. These extra values carry the key `exact_under_distinct_prime_promise`.

## Cost and experiments

All new timings use one pinned core of an Intel Xeon Platinum 8573C, 64-bit Linux and Python 3.12.14. The seven-prime experiments use public factor bounds, 256 parity positions and at most eight exact square tests per end. The square and product checks are exact integer operations. The full row screen over 45 primes compares identical immutable tuples against an independently built reference. The benchmark charges this comparison to verification. Dataset construction and teacher scoring are separate recorded expenses. The bounded search stops when its public bracket cannot decide a midpoint. Its complete-search rates use that stopping rule. The A–F atlas separately measures adding a real trial fallback.

| Workload | Scalar masks, µs/input | Packed windows, µs/input | Exact teeth, packed and scalar | Certified true-path decisions |
| --- | ---: | ---: | ---: | ---: |
| Fresh products with factors in [257, 4093] | 35.85 | 8.09 | 3,563 / 4,096 | 38,133 / 44,180 |
| Fresh products with factors in [524288, 1048575] | 80.23 | 8.20 | 178 / 1,024 | 3,008 / 17,903 |
| All distinct prime pairs in [2048, 4093] | — | — | 32,385 / 32,385 | 306,962 / 306,962 |

The times are median per-input setup, online search and verification together, excluding shared build. In the large cohort build cost was 194.16 µs for scalar masks and 172.49 µs for packed windows. First-answer costs were 299.7 and 198.0 µs. Charging the build over 1,024 distinct inputs gives 80.43 and 8.37 µs/input. Against the zero-index Euler scan, the packed build paid off at an estimated four distinct inputs in the broad cohort and two in the larger cohort. On the 45-prime row workload, precomputing every sorted row overtook square flags at an estimated 255 distinct products. `null` payback denotes no positive ongoing saving in that comparison. A one-input experiment with 256 midpoint offsets counts as one distinct input.

The seven square flags occupy 13 bytes on disk. Reconstructing all 75 signed-sum masks requires 171 packed bytes in a fixed-row-width encoding. Tiling for 256-position windows uses 2,604 bytes in a fixed-width byte layout. The separate Python heap measurements include decoded tables, cached rows, temporary values and outputs. The full study archive's earlier byte counts refer to its own serialization.

## Reproduce

From the repository root with Python 3.10 or later and SymPy installed for the historical sawtooth implementation, run the following commands. The timing comparison and resource sampler use Linux.

~~~sh
python3 problems/rsa/code/atlas-maps/check_residues.py
python3 problems/rsa/code/atlas-maps/bench_residues.py > benchmark-local.json
git worktree add --detach ../math-residue-baseline a846b733928a1c1e3da991d09de1b9a0b1c740dd
python3 problems/rsa/code/atlas-maps/check_residues.py --previous-rsa ../math-residue-baseline/problems/rsa
python3 problems/rsa/code/atlas-maps/compare_residue_versions.py ../math-residue-baseline/problems/rsa > version-comparison-local.json
~~~

Passing `--write-tables` to the checker regenerates both portable data files. The pinned baseline is the repository version that already includes the fixed minus-three, two-square, Kronecker and Lucas observations. The comparison hashes every inherited non-cost field, exercises the historical factor search in both prime-cut modes, and checks bounded exits as well as successful traces. Earlier profile and wheel hashes are recorded in the version comparison.

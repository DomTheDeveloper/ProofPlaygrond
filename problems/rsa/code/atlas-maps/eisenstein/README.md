# Reproducing the Eisenstein study

The [paper](../../../papers/eisenstein-arcs/paper.pdf) gives the discrete coverage theorem for the fourth-root search and the assumptions for the sixth-root residue reduction. The [original fixed −3 study](fixed-minus3.md) gives the tangent-line decision method. The [atlas](../README.md) uses both norm-search implementations.

Run the following commands from this directory. The tangent-line method uses standard Python. The lattice programs use SymPy. The recorded numerical experiments used Python 3.12 and SymPy 1.14.

```sh
python minus3.py 91 --all
python eisenstein_blocks.py 41449 -m 2
python global_cover.py 41449 -m 2
python check_identities.py
```

The global and fixed-grid searches both give (200, 7) and (123, 112) at 41,449. Their determinant gives the divisor 181. A complete scan at 55 has no norm representations.

The earlier enumeration data are in `trials.csv` and `arc-trials.csv`. The later study records the local disks in `local_trials.csv`, separated arcs in `global_trials.csv`, supplied residue classes in `residue_trials.csv`, and the factor-size bands in `dyadic_trials.csv`. The JSON files summarize these runs. Timings describe the original runs and vary by machine. Regenerating a table writes to the corresponding CSV or JSON file.

```sh
g++ -O2 -std=c++17 exact_lll.cpp -lgmpxx -lgmp -o exact_lll
python benchmark.py
python check_arcs.py
python compare.py
python benchmark_local.py
python benchmark_global.py
python benchmark_residue.py
python check_dyadic.py
```

`figure.py` regenerates the figure with Matplotlib, NumPy and mpmath. The [typesetting directory](../../../papers/eisenstein-arcs/) contains the published PDF, its editable TeX and Markdown, and the figure needed to compile the paper.

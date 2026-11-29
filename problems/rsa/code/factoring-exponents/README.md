# Reproducing the factoring exponent study

The programs use Python 3.10 or later. The dense network and prime generators require NumPy and SymPy. Compile the native solver with GCC or Clang and GMP development headers. All synthetic inputs and the recorded wall times are in the [evidence directory](../../artifacts/factoring-exponents/rank-and-work/).

From this directory run the following in a shell:

```sh
python rates/check_counts.py
python grid-cost/check_counts.py
python contraction/ternary_spectrum.py
python contraction/check_widths.py
cd rank-and-work
c++ -O3 -std=c++17 block_factor.cpp -lgmpxx -lgmp -o block_factor
c++ -O3 -std=c++17 test_arithmetic.cpp -lgmpxx -lgmp -o test_arithmetic
./test_arithmetic
python verify_results.py
python check_network.py
python check_envelope.py
python check_blocks.py --fast
```

Omit `--fast` for the large fixtures and held-out products through 120 bits. Run `python check_budget.py` for the separate tuning panel. The solver takes just the product, and optional `--blocks` selects the deterministic block arithmetic alone.

[Exact coefficient ranks](Factoring-exponents-and-exact-ranks.ipynb) · [Ratio and residue hints](Sixth-root-factoring-tradeoff.ipynb) · [Sixth root and the limit](../sixth-root/study.ipynb) · [Paper](../../papers/factoring-exponents/paper.pdf)

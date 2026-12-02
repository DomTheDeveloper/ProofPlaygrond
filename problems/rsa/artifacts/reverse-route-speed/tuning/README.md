# Training-only wheel selection

By **Dom the Developer**. December 2, 2026.

[fermat-tuning.json](fermat-tuning.json) records comparison of plain Fermat,
parity-only Fermat, and wheels of modulus 8, 16, 32, 64, and 128 on exactly
the 75 training inputs. Each measurement block contains seven calls, with
11 rotated repetitions. The variant with the smallest aggregate sum of
per-case medians was wheel 128. No held-out timing was used for selection.

[selection.json](selection.json) freezes that choice, the training receipt
hash, and the selected standalone implementation's source/table hashes.
The training prototypes contain per-call integer work counters; the final
selected kernel removes those counters from ordinary timed calls while
preserving the chosen mathematical residue-skipping rule. The final
performance comparison uses the selected kernel and includes uninstrumented
controls. Training times are not substituted for final held-out results.

The original source snapshots are preserved as
[fermat_variants.py.txt](fermat_variants.py.txt) and
[tune_fermat.py.txt](tune_fermat.py.txt). To reproduce their original layout,
copy them into a temporary directory as `fermat_variants.py` and
`tune_fermat.py`, then put copies of the frozen
[dataset.json](../benchmark/dataset.json) and
[expected.json](../benchmark/expected.json) in its `benchmark/` subdirectory.
Run `python tune_fermat.py` there. It selects only rows marked `train` and
writes a fresh `fermat-tuning.json` beside the script.

Timings may differ on a new machine. The historical choice and original
receipt should remain unchanged; choosing a different method after seeing
test performance requires a new evaluation split for a new held-out claim.

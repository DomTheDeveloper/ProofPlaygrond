# Fixed algebraic-sequence and graph checks

By **Dom the Developer**.

These programs have fixed small domains and accept no command-line arguments. They are exact mathematical fixtures, not arbitrary-input factoring tools.

Run from the repository root:

    python3 problems/rsa/code/algebraic-sequences/round15/experiment/validate_fixed_sequence.py
    python3 problems/rsa/code/algebraic-sequences/round15/polynomial_fixture/validate_polynomial_fixture.py
    python3 problems/rsa/code/algebraic-sequences/round16/experiment/forward_graph_census.py

Results are written under **problems/rsa/artifacts/algebraic-sequences/**. The first program reads the packaged round14 tiny baseline only after independently computing and validating all current results. The second uses known generated catalogue labels. The third constructs graphs from all 33 known prime pairs in its hard-coded 3- through 6-bit intervals.

Only output/baseline paths were adapted from the original round15 fixtures for the repository layout. The arithmetic and fixed domains are unchanged. Diagnostic times vary on rerun and are not speedup or scaling measurements.

The large graph record is published as **results.json.gz**. A rerun emits its uncompressed **results.json**; compare mathematical fields while ignoring the diagnostic elapsed-time field. The compressed record retains all graphs, paths, comparisons, and coefficient arrays.

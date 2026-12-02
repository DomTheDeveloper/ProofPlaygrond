# Fixed algebraic-sequence and graph checks

By **Dom the Developer**.

These programs have fixed small domains and accept no command-line arguments. They are exact mathematical fixtures, not arbitrary-input factoring tools.

Run from the repository root:

    python3 problems/rsa/code/algebraic-sequences/round15/experiment/validate_fixed_sequence.py
    python3 problems/rsa/code/algebraic-sequences/round15/polynomial_fixture/validate_polynomial_fixture.py
    python3 problems/rsa/code/algebraic-sequences/round16/experiment/forward_graph_census.py
    python3 problems/rsa/code/algebraic-sequences/round16/product_join/validate_fixed_join.py

Results are written under **problems/rsa/artifacts/algebraic-sequences/**. The first program reads the packaged round14 tiny baseline only after independently computing and validating all current results. The second uses known generated catalogue labels. The third constructs graphs from all 33 known prime pairs in its hard-coded 3- through 6-bit intervals.

The fourth checks a separate structural predictor whose only argument is N. It computes the low three operand-XOR bits and either an exact joining layer or an upper bound. The predictor assumes distinct odd equal-width operands and does not test that promise or return factors. All 33 predictions are completed before the validator inspects the reference operand or graph labels. Its fixed input cap is 3599; no arbitrary-input command line is provided.

This validator reads the packaged **round16/experiment/results.json.gz** directly. Its SHA256 guard applies to the decompressed reference snapshot. A graph-census rerun is not a prerequisite, and does not overwrite that compressed snapshot. The predictor has no imports, reference-data access, or factor lookup. The validator records all predictions and ground truth separately, including the modulo-16 collision that prevents extrapolating the low-XOR identity.

Only output/baseline paths, reference-snapshot hashes, and the compressed-reference reader were adapted for the repository layout. The arithmetic and fixed domains are unchanged. Diagnostic times vary on rerun and are not speedup or scaling measurements.

The large graph record is published as **results.json.gz**. A rerun emits its uncompressed **results.json**; compare mathematical fields while ignoring the diagnostic elapsed-time field. The compressed record retains all graphs, paths, comparisons, and coefficient arrays.

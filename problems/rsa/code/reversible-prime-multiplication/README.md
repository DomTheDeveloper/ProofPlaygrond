# Reversible prime-multiplication circuits and checks

By **Dom the Developer** · December 2, 2026

These are bounded mathematical verifiers, explicit small circuits, fixed-factor circuit generators, and optional SMT synthesis. The uniform width-only conjecture remains open.

## Conventions

Bit 0 is least significant. Input `p || q` means `(p << k) + q`, on exactly `2k` wires. Each NCT gate flips one target when all listed controls are 1; no controls means NOT. The two constant-factor generators explicitly receive or hardwire the smaller factor. They do not recover an unknown factor.

## Reproduce from the repository root

The verifiers use Python's standard library only:

```sh
python3 problems/rsa/code/reversible-prime-multiplication/verify.py --output problems/rsa/artifacts/reversible-prime-multiplication/checks.json
python3 problems/rsa/code/reversible-prime-multiplication/verify_examples.py
python3 problems/rsa/code/reversible-prime-multiplication/fixed_factor_families.py
python3 problems/rsa/code/reversible-prime-multiplication/known_odd_factor_circuit.py
python3 problems/rsa/code/reversible-prime-multiplication/local_even_completion_check.py
python3 problems/rsa/code/reversible-prime-multiplication/verify_components.py
```

The first and third commands write their result JSON under the artifact directory. The other commands print results. Recorded JSON files are in [the artifact directory](../../artifacts/reversible-prime-multiplication/). Timing fields can vary between runs.

## Files

- `verify.py`: canonical path-closing permutation, short-cycle bound and parity repair, widths 2 through 8.
- `nct_common.py`: independent gate evaluation and exhaustive finite-state verification.
- `verify_examples.py`: delivered all-prime-pair circuits at widths 2 and 3, and the three-bit carry permutation.
- `fixed_factor_families.py`: q=2 and q=3 linear gate constructions, exhaustive checks and optional full BFS for the local three-bit circuit.
- `known_odd_factor_circuit.py`: explicit compiler for a supplied odd constant, with an O(k^5) gate upper bound.
- `local_even_completion_check.py`: even completion by locally inserting reserved register values.
- `verify_components.py`: independent arithmetic checks of borrowed-wire multi-control gates, controlled increments and supplied odd constants.
- `synthesize.py`: optional bounded SMT synthesis for small widths.

The fixed-factor gate counts are `3k+1` for q=2/all p, `2k-1` for q=2/odd p, `9k+2` for q=3/all p, and `9k-8` for q=3/odd p. Gate-list construction is linear in the number of emitted gates; encoding wire indices adds a logarithmic bit cost.

## Optional synthesis

Install the pinned optional dependency in `requirements-synthesis.txt`, then run:

```sh
python3 problems/rsa/code/reversible-prime-multiplication/synthesize.py --k 3 --length 8 --timeout-ms 30000 --output replay-k3.json
```

The eight-gate six-wire circuit is exhaustively verified and also proved in Lean. SMT reported UNSAT for shorter lengths, but no separately checked UNSAT certificate is supplied; the publication reports an upper bound. At width four, searches at 24 and 48 gates each reached a 60-second timeout. A timeout establishes no lower bound.

The single-NOT and single-Toffoli examples at width two are distinct valid completions. The Lean file checks the Toffoli version; the JSON also records the NOT version.

[Full paper](../../papers/reversible-prime-multiplication/) · [Lean source](../../lean/reversible-prime-multiplication/)

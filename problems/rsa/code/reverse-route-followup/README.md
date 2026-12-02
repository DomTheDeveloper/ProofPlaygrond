# Reproduction code

By **Dom the Developer**.

This directory contains bounded graph searches, independent witness verification,
Lean certificate generators, and the exhaustive small-width ANF audit for
[the follow-up paper](../../papers/reverse-route-followup/).

## Check the frozen results

These two commands use only Python's standard library:

```sh
python3 problems/rsa/code/reverse-route-followup/verify_results.py
python3 problems/rsa/code/reverse-route-followup/audit_degree.py
```

The first independently reconstructs each promised prime-pair domain, verifies
every edge and endpoint, checks vertex disjointness, constructs the current-word
transition, and recovers both factors after a fixed number of iterations. It
also checks all 32 Hamming lower bounds. It does not import the search solver.
The second checks every odd target and odd input at precisions 3 through 11
using an exact word-valued Boolean Möbius transform. Both write fresh receipts
under `problems/rsa/artifacts/reverse-route-followup/`.

The focused code-30 verifier is also available:

```sh
python3 problems/rsa/code/reverse-route-followup/packing/verify_top_sentinel.py
```

The complete mathematical optimality claims are established by the Lean
project; checking the finite witness alone does not prove the lower bounds.

## Re-run bounded searches

Install `requirements.txt` in an isolated Python environment, then run:

```sh
python3 -m pip install -r problems/rsa/code/reverse-route-followup/requirements.txt
python3 problems/rsa/code/reverse-route-followup/packing/pack_shortest.py --width 4 --encoding raw
python3 problems/rsa/code/reverse-route-followup/packing/pack_shortest.py --width 4 --encoding separated
python3 problems/rsa/code/reverse-route-followup/packing/pack_shortest.py --width 5 --encoding separated
python3 problems/rsa/code/reverse-route-followup/packing/pack_bounded.py
python3 problems/rsa/code/reverse-route-followup/alternative_encodings.py
```

`pack_shortest.py` encodes vertex-disjoint choices within each pair's shortest
path DAG. `pack_bounded.py` allows exactly the two-edge detour needed by the
code-0 `(19,2)` route. `alternative_encodings.py` compares the stated safe
constant codes and includes the order-aware top slot `2^n-2`. Its search is not
an exhaustive enumeration of all possible endpoint encodings. The Lean
code-30 optimality proof does check all 32 constants in the specified family.

SAT witnesses may vary with solver versions and search order. A timeout is
recorded as unknown, never as impossibility. The frozen SMT inputs are stored
as `.smt2.gz`; the search scripts emit uncompressed `.smt2` files. The model
manifest records both compressed and uncompressed hashes.

## Regenerate certificates and verify Lean

The `packing/generate_*.py` scripts regenerate the corresponding finite
certificate sections from the frozen route JSON files. They write to the new
Lean project. Hand-written generic lemmas and lower bounds are retained in
their source modules. After regeneration, run the full verifier:

```sh
python3 problems/rsa/lean/projects/reverse-route-followup/verify.py --lean /path/to/lean-4.35.0/bin/lean
```

The verifier compiles exact source files, checks every public theorem's axiom
dependencies, and runs `lake build`. No solver is in Lean's trusted proof path.
See the [claim register](../../papers/reverse-route-followup/CLAIMS.md) for the
distinction between the complete written degree proof and its Lean components.

All searches here are confined to small mathematical test domains. Tables are
compiled from known pairs; this code does not establish efficient uniform
factor selection.

# Reproduce the sawtooth and regulator experiments

The eight study directories contain 109 original Python files, 14 C++ files, two headers and two Makefiles. Editable copies preserve the original release contents. Experiment data, plots, certificates, and the unmodified packages live in the [artifact collection](../../artifacts/sawtooth-regulator/). Each study has its own entry points and inputs.

## Stage one study

Run from this directory with Python 3.11 or newer. Choose a new destination outside the checkout.

```sh
python3 replay.py regulator /tmp/sawtooth-regulator-case
make -C /tmp/sawtooth-regulator-case
python3 ratio48.py /tmp/sawtooth-regulator-case
```

Staging checks the SHA-256 of the original release, reconstructs its directory layout and overlays the editable code. The structured output of the last command can be compared against [the stored exact endpoints](../../artifacts/sawtooth-regulator/results/ratio-48.json). A regulator build requires a C++17 compiler, GMP development headers and libraries, and the MPFR 4 shared library. Install SymPy for the relation and class-number routines. The ECPP verifiers use PARI through the Python package `cypari` as specified in the original code. `python-flint` is useful for optional independent prefix and lattice calculations.

For another study, replace `regulator` with the study argument in the table. Change into that staged directory before running the corresponding commands. Use normal Python with assertions enabled.

| Study argument | Main verification commands |
| --- | --- |
| `regulator` | `make check`, then `python3 verify_jumps.py all` for all 21 archived intervals and the full-size lower bound |
| `membership` | `make verify` |
| `analytic-midpoint` | `python3 experiment.py check` |
| `local-intervals` | `python3 check.py`, followed by the three commands below |
| `descent` | `python3 verify.py` |
| `continued-fractions` | `python3 check.py` and `python3 verify_primes.py` |
| `parity` | `python3 verify.py` |
| `recovery` | `python3 verify.py`, `python3 lift.py --test`, and `python3 affine_products.py --test` |

```sh
python3 interval_certificates.py check --file cut-root-wide.json
python3 interval_certificates.py check --file cut-left-wide.json --address L
python3 interval_certificates.py check --file cut-right-wide.json --address R
```

The original README in each staged directory documents its generation and full-sweep commands. Some verification commands recompute a result. Others read an exhaustive search receipt and validate its inputs, arithmetic, labels or prime certificates. The [verification record](../../artifacts/sawtooth-regulator/verification.json) gives the scope.

## Rebuild the formal inputs and paper

```sh
python3 verify_archive.py
python3 lean_data.py --check
python3 build_paper.py
```

The archive check verifies all 434 members, all 127 editable originals, and the six original report hashes. The next command compares five generated Lean modules with the preserved source data and the separate 48-bit ratio certificate. Running without `--check` regenerates those five files. The second command renders the Markdown paper with Pandoc, emits standalone IEEEtran LaTeX, and compiles twice with pdfLaTeX. Install Pandoc, a LaTeX distribution and IEEEtran for this step. The resulting [TeX source](../../papers/sawtooth-regulator/paper.tex) also builds directly with pdfLaTeX.


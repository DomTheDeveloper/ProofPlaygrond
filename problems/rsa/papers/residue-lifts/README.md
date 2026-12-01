# The Residue Engine

## Prime-Power Lifts, Compressed Sieves, and Rounded Factor Hints

by **@domthedeveloper** · November 30, 2026

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Paper page](index.html) · [Reproducible code](../../code/residue-lifts/) · [Measurements and exact checks](../../artifacts/residue-lifts/)

This follow-up to [The Missing Sum](../missing-sum/) develops exact public constraints on the hidden sum `p+q`. Complete written proofs classify prime-power lifts, compress large local rows into disjoint arithmetic progressions, and support exact interval counting, ranked selection, and candidate reporting. A separate family of rounded-hint theorems gives certified factor intervals and one-candidate decoders when the specified hint is supplied.

### Main results

- **Useful versus redundant lifts.** If `N` is a quadratic nonresidue modulo an odd prime `ell`, every power `ell^E` gives exactly the same sum predicate as `ell`. The paper proves the exact counts and the singular branches when `N` is a residue, together with the distinct binary classification.
- **Compact exact representations.** An odd-prime-power row has a disjoint representation with `O(ell*E)` arithmetic progressions; the binary representation uses `O(E)`. Their CRT composition gives exact counts and rank selection without walking through the interval.
- **Complete candidate extraction.** A two-list CRT reporter stores `A+B` half residues and reports interval hits without constructing all `A*B` combinations. Scalar, segmented, and CRT implementations are compared on identical complete windows.
- **An adaptive implementation.** Proved period reductions preserve every accepted integer while reducing preparation and reporting work on applicable inputs. On the recorded RSA-2048 window, the full cold cost falls from about 3.046 ms to 0.508 ms with exactly the same two survivors.
- **Stable rounded-hint recovery.** Exact values of `floor(sqrt(p*p-q*q))` or `floor(sqrt(3*p*p+q*q))` each determine at most one larger-factor integer candidate. General weighted positive and negative families include certified error bounds and exact integer-root endpoints.

### Evidence and scope

The companion checks 5,981 complete prime-power product rows, 388 complete reporter intervals, 192 recoveries from 64 small balanced semiprimes, 1,145,852 adaptive residue positions, and 66,048 exact rounded-hint intervals. The timing studies include 405 original-reporter and 252 adaptive ordered-output comparisons; every comparison passes.

The public RSA-280 and RSA-2048 experiments compute exact local-survivor counts, ranks, or complete outputs in declared windows. No challenge factorization is claimed. Rounded hints are supplied to their decoder; the implementation does not obtain those hints from `N` alone. Build, setup, online work, verification, index storage, and peak space are recorded separately.

Prime-power cardinalities and the two-list framework have established prior art in Bower, Evans, Luo, and Miller and in Hittmeir. The paper credits those sources and presents a complete constructive treatment with reproducible implementations. It makes no historical priority claim and includes no new Lean formalization.

### Reproduction

From the repository root:

```sh
python3 problems/rsa/code/residue-lifts/verify_theorems.py
python3 problems/rsa/code/residue-lifts/verify_theorems.py --benchmark --cpu 1
python3 problems/rsa/code/residue-lifts/benchmark.py
python3 problems/rsa/code/residue-lifts/adaptive_benchmark.py
python3 problems/rsa/code/residue-lifts/verify_rounded_hints.py --output problems/rsa/artifacts/residue-lifts/rounded-verification.json
python3 problems/rsa/code/residue-lifts/make_figures.py
cd problems/rsa/papers/residue-lifts
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Choose a CPU allowed by the host, or omit the optional `--cpu` flag. The verifiers use the Python standard library; figure generation requires NumPy and Matplotlib. PDF compilation requires the LaTeX packages declared in `paper.tex`. Exact results should reproduce; timing and allocation values depend on the host. The manuscript cites the archived measured edition.

[RSA collection](../../) · [Mathematics work](../../../../) · [Proof catalogue](../../../proofs/) · [Personal site](https://domthedeveloper.com/)

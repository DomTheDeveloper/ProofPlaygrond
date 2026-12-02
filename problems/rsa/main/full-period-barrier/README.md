# **The Full-Period Barrier**

## Exact Limits of Quadratic Collision Compression

**Dom the Developer (@domthedeveloper)** · December 1, 2026

[Paper page](index.html) · [PDF](paper.pdf) · [LaTeX source](paper.tex) · [Standalone Lean proof](lean/FullPeriodBarrier.lean) · [Verification record](verification/verification.json)

This paper proves exact limitations of normalization and explicit period-table compression for the shifted quadratic collision count. Its central aggregate result applies to **every positive odd modulus**, including prime powers and nonsquarefree composites. The mathematical proofs are accompanied by a self-contained Lean 4.19.0 artifact and reproducible bounded arithmetic controls.

## Main aggregate theorem

For a positive odd integer $D$, define

$$
I_{D,y}(x)=\mathbf{1}_{\{x^2-y^2\equiv1\pmod D\}},
\qquad
G_D(x)=\sum_{y=0}^{D-1}I_{D,y}(x).
$$

Pairing each nonzero residue $y$ with $D-y$ gives the exact identity

$$
G_D(x)=\mathbf{1}_{\{x^2\equiv1\pmod D\}}
       +2\sum_{y=1}^{(D-1)/2}I_{D,y}(x).
$$

Consequently,

$$
\boxed{G_D(x)\bmod2=\mathbf{1}_{\{x^2\equiv1\pmod D\}}.}
$$

For every nonnegative shift $m$,

$$
\boxed{
\bigl(\forall x\in\mathbb Z,\ G_D(x+m)=G_D(x)\bigr)
\quad\Longleftrightarrow\quad D\mid m.
}
$$

Thus **the least positive period of $G_D$ is exactly $D$**. No primality, squarefreeness, or supplied prime decomposition is assumed. The equivalence includes period zero; the least-period statement concerns positive shifts.

The result also applies to the actual aggregated remainder correction. With $\rho_D$ denoting the Euclidean remainder and $P_y(x)=x^2-y^2-2$, let

$$
H_D(x)=\sum_{y=0}^{D-1}
\bigl(\rho_D(P_y(x))-\rho_D(P_y(x)+1)\bigr).
$$

Then $H_D(x)=D G_D(x)-D$, and **its periods are also exactly the multiples of $D$**. The proof obtains the period obstruction from parity: a period of $G_D$ preserves the root indicator, and shifting its roots $1$ and $-1$ forces $D\mid4m$. Oddness allows cancellation of four. The Lean counterparts are in the `CertifiedSieve.AggregatePeriod` namespace of the [standalone source](lean/FullPeriodBarrier.lean).

## Contributions and exact scope

The paper supplies complete proofs of the following linked statements:

- **Exact floor representation.** For each fixed $y$, the collision indicator is the unit-offset floor increment for $P_y(X)=X^2-y^2-2$, offset $E=1$, and denominator $D$. The constant $-2$ distinguishes the shifted collision count from the unshifted one.
- **Normalization and polynomial-period obstructions.** These row polynomials have coefficient content one, and any integer dividing all their values must divide one. A monic quadratic modulo an odd $D$ has least positive modular-function period $D$.
- **True indicator, correction, and aggregate periods.** The zero-row root indicator and correction have full period. The aggregate parity theorem proves that summing the other variable does not shorten the exact period either. Individual empty rows may still have constant corrections.
- **Exact count accounting.** If $k_y$ is a complete row count and $C_y$ its complete correction total, then $C_y=D(k_y-1)$. A zero correction total therefore means **one collision**, not an empty row. For $R_D(1)=\sum_{x=0}^{D-1}G_D(x)$ and the complete aggregate correction $C$, one has $C=D(R_D(1)-D)$.
- **A constructor-specific cost statement.** Applying the existing separate-polynomial-period table constructor independently to all $D$ rows requires at least $D^2$ declared correction-source evaluations; the least accepted period gives equality. This accounts for that construction, not every possible evaluator.

**Full period does not imply hard summation.** The paper proves that

$$
f_D(i)=\left\lfloor\frac{i+1}{D}\right\rfloor-
       \left\lfloor\frac iD\right\rfloor
$$

has least positive period $D$, while its prefix telescopes to $\lfloor n/D\rfloor$. Under a distinct-odd-semiprime promise, the full-period row $x^2\equiv1$ also has the known complete count four. These examples make the boundary explicit: the results constrain complete explicit period tables and leave other summation laws open.

The paper makes no claim of solving RSA, a faster general factoring algorithm, a general summation-complexity lower bound, or publication priority.

## Formal coverage and verification evidence

The current [verification record](verification/verification.json) reports **337 individually audited Lean theorems**, including the supporting arithmetic and prepared-evaluator dependencies. This is the count of the standalone proof artifact, not a claim of 337 new results in the paper. The file uses **Lean 4.19.0 and Std only**, contains all required project source, and builds with warnings treated as errors.

The audit records 27 theorems without axiom dependencies. The remaining dependencies are limited to the standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`. The [theorem inventory](verification/theorems.tsv) and [audit transcript](verification/lean-audit.txt) give the individual results. The [source-module manifest](verification/source-modules.json) identifies the 16 included modules.

Formal coverage includes polynomial content and period obstructions, root-indicator and correction periods, shifted-collision accounting, aggregate parity and periods, checked prepared plans, cache bounds, declared construction counts, table lengths, and the telescoping example.

The paper's standard bijection $R_D(1)=\varphi(D)$ and four-root semiprime observation are proved mathematically; they are not presented as new Lean finite-cardinality theorems. Adding the per-row construction counts is explicit cost accounting, not a formal total bit-complexity model. The bounded Python checks do not constitute a formal refinement proof of Python execution.

The executable evidence separates Python assertions from Lean/Python comparisons:

| Evidence | Recorded result |
| --- | ---: |
| Bounded Python assertions, each with a unique assertion key | **26,124** |
| Odd moduli in those controls | **51**, all odd $1\le D\le101$ |
| Additional even-modulus controls | $D=2,4,8$ |
| Actual Lean/Python aggregate-value comparisons | **399** |

The 399 comparisons use freshly compiled Lean output on 13 fixed moduli up to 101. Each complete aggregate value counts as one scalar comparison; summands, parity consequences, and the single output batch are not counted again. Details are in [aggregate-checks.json](verification/aggregate-checks.json) and [verification.json](verification/verification.json). The universal results come from the proofs, not extrapolation from the bounded controls.

## Reproduce the Lean build and checks

Run the commands below from this paper's directory. Use the Lean 4.19.0 executable; [lean/lean-toolchain](lean/lean-toolchain) records the exact toolchain identifier. Python verification requires only Python 3 and its standard library. Neither Mathlib nor a Lake project is needed for this standalone file.

```bash
LEAN419=/absolute/path/to/lean-4.19.0/bin/lean

"$LEAN419" --version
"$LEAN419" -DwarningAsError=true \
  -o lean/FullPeriodBarrier.olean lean/FullPeriodBarrier.lean

python3 verification/verify.py --lean "$LEAN419"
```

The verification script independently rebuilds the standalone source in a temporary import path, checks every theorem's axiom audit, compares actual Lean aggregate outputs with an independent integer calculation, and reruns the fixed bounded controls. It regenerates the reports and transcripts in `verification/`.

To run only the bounded Python controls:

```bash
python3 verification/verify_aggregate.py
```

The controls accept no target modulus or factor-recovery request; they use the fixed small inputs recorded above.

## Build the PDF

A standard pdfLaTeX installation with `amsmath`, `amsthm`, `amssymb`, `array`, `booktabs`, and `hyperref` is sufficient. The source is self-contained and requires no external figure files, bibliography database, or project macros:

```bash
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```

Alternatively:

```bash
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Both produce `paper.pdf`. The second pdfLaTeX pass resolves the manuscript's internal references. [Document checks](verification/document-checks.json) record compilation and page inspection for the publication edition; the mathematical proof, Lean source, and historical executable verification records retain their original scope.

## Artifact integrity

[SHA256SUMS](SHA256SUMS) records the distributed artifact hashes. The verification record also includes source hashes, and [source-modules.json](verification/source-modules.json) records the provenance of the standalone Lean source. Check the distributed files before rerunning verification, which regenerates timestamped receipts.

```bash
sha256sum -c SHA256SUMS
```

The paper, proof source, and verification receipts should be read together: the paper states and proves the mathematics, the Lean file supplies the listed formal counterparts, and the receipts document the reproducible executable checks and their limits.

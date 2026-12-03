# Semiprime research from the factoring and restoration study

[Preserved research record: rounds VI–XIII](research-record/) · [Collective evaluation and new exact checks](../experiments/collective-evaluation/) — 65 byte-preserved historical files, plus the separately located evaluator. Proof notes, historical receipts, generator-known answers, and new executed structural checks have explicit provenance and scope.

[Faster Bounded Factor Recovery](reverse-route-speed/) ·
[Code](../code/reverse-route-speed/) ·
[Historical 21-theorem Lean project](../lean/projects/reverse-route-speed/) ·
[Historical formal verification receipt](reverse-route-speed/formal/lean-verification.json).
Fixed synthetic experiments through 32 product bits compare faster
affine-row traversal with a separately evaluated classical Fermat
residue-wheel control. Solvers receive only `N`; expected factors are kept
separate for verification. The formal claims concern arithmetic identities
and local invariants. No polynomial-time or cryptographic-scale factor
recovery is claimed.

[Euclidean Descent in Reverse Multiplication](../papers/reverse-route-blocks/) ·
[Data and reproduction evidence](reverse-route-blocks/) ·
[Integrated receipt: 43 new public Lean theorems](reverse-route-blocks/lean-verification.json) ·
[Code](../code/reverse-route-blocks/).
Exact affine rectangle counting and direct selection of the least compatible
witness are evaluated through 4096-bit coordinate precision. All 4,042 fixed
small `N`-only controls recover their factors. No 4096-bit factorizer or
polynomial-cost global selector is claimed.

[Precision Doubling and the Cost of Reverse Multiplication](../papers/reverse-route-scaling/)
now supplies an end-to-end Lean degree theorem, the four-bit top-slot code-14
obstruction and exact 64-edge repair, and supplied-operand Newton evaluation.
[Integrated receipt: 196 new public theorems](reverse-route-scaling/lean-verification.json)
(128 degree, 37 routing, 31 precision) ·
[Routing evidence](reverse-route-scaling/obstruction/README.md) ·
[8192-bit supplied-operand measurements](reverse-route-scaling/arithmetic/kernel_benchmark.json) ·
[Scaling and cost scope](reverse-route-scaling/scaling/SCALING_NOTES.md).
An efficient uniform selector of ordinary factors from `N` alone remains open.

[The Missing Sum: completed solver, challenge attempts, exact CRT counts and proofs](missing-sum-extraction/)

[From Residues to Recovery: 29 actual challenge attempts, bounded solve(x), exact continuation and multiplier measurements](challenge-solver/) · [Per-target results](challenge-solver/summary.csv)

[Verified solve(x) integration, missing-sum audit, and paired capability benchmarks](solver-strength/)

[Index-map identities, character checks, exact fibers and ECM witness](index-map/) · [Paper](../papers/index-map/) · [Verifier](../code/index-map/)

[Hurwitz cutoff tables and evaluator checks](hurwitz-cutoff/checks.json)

[Sawtooth midpoints, regulator evaluations and structured 2048-bit recovery](sawtooth-regulator/)

[Factor-error study and the four archived experiments](factor-error/README.md)

[Certified midpoint exclusions and signed measurements](signed-midpoints/README.md)

| Topic | Paper or research record | Lean | Python | Witnesses |
| --- | --- | --- | --- | --- |
| Equal pairwise GCDs and LCMs | [IEEE paper](../papers/gcd-sunflowers/paper.pdf) | [Proofs](../lean/projects/gcd-sunflowers/) | [Verifier](../code/gcd-sunflowers/verify.py) | [Witnesses and proofs by result](gcd-sunflowers/) |
| Prime products and binary multiplication | [Paper](../binary-product-polytopes/paper.pdf) · [TeX](prime-products/paper.tex) | [Restoration](../lean/projects/restoration/) · [GCD sunflowers](../lean/projects/gcd-sunflowers/) | [Enumeration](../code/prime-products/) | [Counts](../witness/prime-products/) |
| Nested missing-digit restoration | [Paper](nested-restoration/paper.pdf) · [TeX](nested-restoration/paper.tex) | [DoubleDigits](../lean/projects/nested-restoration/) | [Addition and counting](../code/nested-restoration/) | [Enumerations](../witness/nested-restoration/) |
| Binary multiplication carries | [Paper](carry-factor/paper.pdf) | [CarryFactor](../lean/projects/carry-factor/) | [Models and tests](../code/carry-factor/) | [Labeled panels](../witness/carry-factor/) |
| Learning the carry recurrence | [Paper](carry-recurrence/paper.pdf) · [TeX](carry-recurrence/paper.tex) | [Arithmetic, learning and local limits](../lean/projects/carry-recurrence/) | [Search and verification](../code/carry-recurrence/) | [Certificates](../witness/carry-recurrence/) |
| Divisor intervals and residues | [Results](../witness/interval-residues/) | [Budget](../lean/projects/interval-residues/) | [Decoder and trials](../code/interval-residues/) | [Inputs and lattice records](../witness/interval-residues/checks/) |
| Upper product and multiplier search | [Paper](upper-words/paper.pdf) · [TeX](upper-words/paper.tex) | [Decoder, carry bounds and conjectures](../lean/projects/upper-words/) | [Decoder and tests](../code/upper-words/) | [Worked certificates](../witness/upper-words/README.md) |
| Sixth-root tradeoff | [Small-factor paper](../small-factor-sixth-root/paper.pdf) | [Grid cost](../lean/projects/grid-cost/) | [Original computational notebook](../code/sixth-root/study.ipynb) | [Calculations in notebook](../code/sixth-root/study.ipynb) |

The one-square-root theorem assumes the factor form in its statement. Finding a useful multiplier or a fourth-root-accurate gap list on every semiprime in deterministic polynomial bit time remains open. [Formal statements and proof status](../lean/FACTORING-STUDY.md).

[Companion sawtooth studies](sawtooth/README.md)

[Factoring exponents, weighted divisor counts and the verified benchmark suite](factoring-exponents/README.md)

[Prime-product rows, square forms and exact midpoint counts](tooth-midpoint/README.md) · [Paper](../papers/tooth-midpoint/paper.pdf) · [Lean](../lean/TOOTH-FORMULAS.md) · [Python](../code/tooth-midpoint/).

[Pascal prediction and RSA-280](pascal-prediction/README.md) · [Claim-by-claim Lean register](pascal-prediction/claims.md)

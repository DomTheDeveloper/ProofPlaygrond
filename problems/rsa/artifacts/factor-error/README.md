# Factor-error study and case 21

[IEEE paper](../../papers/factor-error/paper.pdf) · [Markdown](../../papers/factor-error/paper.md) · [TeX](../../papers/factor-error/paper.tex) · [Lean claim register](../../lean/projects/factor-error/README.md) · [Python and reproduction](../../code/factor-error/README.md)

The original archive, recorded in the collection's source register as `factor-error-experiments.zip`, had SHA-256 `847d23fd00f0015ed391f48865d1a3d086edc218b3b827022b12862516f79efa`. All 223 member payloads are preserved. The [member register](members.tsv) lists each original relative path, byte count, SHA-256 and present location. The [evidence ZIP](experimental-data.zip) holds the 175 original data, image and text files. The other 48 members are source files under the requested code directory. The replay command reconstructs the original file tree with member hashes intact. ZIP metadata and compression differ from the source container.

| File | What it contains |
|---|---|
| [cases.json](cases.json) | Exact decimal integers for #19, #20 and #21, with supplied factors for the two controls |
| [factor-percentage-error.png](factor-percentage-error.png) | Original figure accompanying the V and the 192-product measurements |
| [historical-192.csv](historical-192.csv) | Published-to-thread summary of the original 192 probable-prime products |
| [heldout-192.json](heldout-192.json) | Independent rescore of rows 1–192 of the archived held-out batch 4 |
| [grid-audit.json](grid-audit.json) | High-precision estimates, exact products, gcds, trial and Fermat counts, and run-time projections |
| [verifier-replay.json](verifier-replay.json) | Equality of all non-timing output fields for the four archived verification entry points |
| [kernel-axioms.txt](kernel-axioms.txt) | Output of the Lean dependency audit for every public theorem |
| [Lean verification](../../lean/projects/factor-error/verification.json) | Pinned formal environment, declaration counts, kernel trust audit and verified finite certificates |

## Contents of the original studies

| Location in the restored tree | Subject |
|---|---|
| Top level | Training and held-out labeled products, matched products, feature predictions and the error-sign figure |
| `interval-study/` | Weighted heights, feasible bands, attained exclusions, a finite allocation bound and progression-product comparisons |
| `sum-study/` | Half-sums, modular signatures, CRT windows, fixed layouts, signed offsets and blinded recovery |
| `lift-study/` | Prime-power counts, 64-profile portfolios, normalized half-sum shape, boundary experiments and Fourier survivors |
| `case21-focus/` | Exact inputs to the integer polynomial and grid checks, directional radii, ratio sweep, order records, overlap counts and curve trials |

The 12.6 ms number belongs to the historical 15-run timing of one pass. The $10^9$ checks per second in the coverage table is an assumption. The archive contains the original 192-product summary and figure. The row-level data explicitly identified for this edition belong to the separate held-out rescore. Case 21 remains composite with unknown factors.

To rebuild the paper from the RSA directory with TeX Live and IEEEtran, run `(cd papers/factor-error && latexmk -pdf paper.tex)`. The TeX source reads the preserved figure from this evidence directory.

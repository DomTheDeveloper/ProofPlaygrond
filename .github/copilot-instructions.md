# Repository structure

Keep the repository root limited to:

- `.github/` — repository instructions, workflows, and maintenance tooling
- `lean/` — the master proof and efficiency-question project, requested by the owner on December 2, 2026
- `problems/` — all mathematical work and subject collections
- `playground/` — exploratory or recreational material
- `README.md` — repository catalogue
- `index.html` — public catalogue page

Within `problems/`:

- Store each individual result, paper, proof, formalization, or research project in its own descriptive slug directory.
- Keep `problems/collections/` for subject-level catalogue pages.
- Keep `problems/new-math/` for the New Math reading list.
- Keep `problems/rsa/` for RSA and integer-factorization work.

Do not create root-level `collections/`, `new-math/`, `papers/`, or `rsa/` directories. There is no separate papers directory: papers belong inside their corresponding `problems/<slug>/` directory, normally as `paper.pdf` and `paper.tex`.

When moving or adding content:

1. Preserve the structure above.
2. Update the relevant subject catalogue, `README.md`, canonical URLs, and relative links in the same change. Change the root `index.html` only when the owner explicitly requests a homepage update, subject to the homepage policy below.
3. Keep completed work and exploratory work clearly separated; use `playground/` only for unfinished or recreational material.
4. Do not duplicate a paper or project in more than one directory.

## Preserve the curated homepage

The owner explicitly reaffirmed this layout on December 2, 2026. The root
`index.html` is a curated front page, not a feed of every new research result.

- Keep **Esoteric mathematics** (Ontic Mathematics and Esoterica Mathematica),
  **Just for Fun** (Wumbology and Fictional Mathematics), and **Proposed mathematical
  frameworks**, including the **New Math reading list**, visible above RSA.
- Keep **RSA and cryptography** to exactly **three featured entries**, followed by
  the link to the full series at `problems/rsa/`. Add other RSA publications to
  the RSA catalogue rather than expanding the front page.
- Preserve the section navigation, featured work, mobile layout, and public byline
  **Dom the Developer**. Keep the owner's legal name private.
- Research publication, proof consolidation, and bulk branch integration must
  preserve these homepage choices. An explicit owner request may change them.
- Start any requested homepage edit from the latest `main`. During a merge,
  compare `index.html` with current `main`; never resolve a conflict by replacing
  it wholesale with the version from an older research branch.
- Before merging a homepage change, inspect its complete diff and confirm that
  Wumbology, the other sections above, their links, and the three-entry RSA limit
  remain intact. Preserve concurrent additions to the proof catalogue.

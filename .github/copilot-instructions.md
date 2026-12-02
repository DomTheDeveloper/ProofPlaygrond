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
2. Update `README.md`, `index.html`, collection pages, canonical URLs, and relative links in the same change.
3. Keep completed work and exploratory work clearly separated; use `playground/` only for unfinished or recreational material.
4. Do not duplicate a paper or project in more than one directory.

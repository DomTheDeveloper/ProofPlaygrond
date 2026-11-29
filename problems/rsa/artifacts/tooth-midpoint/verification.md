# Verification record

The repository’s pinned Lean 4.35.0 build imported all ten modules, checked 119 named theorems and lemmas, and completed the four executable arithmetic guards. The audit output names each theorem’s axiom dependencies. [Successful Lean and Python job](https://github.com/DomTheDeveloper/math/actions/runs/46253960853/job/141318269803) · [Audited source](https://github.com/DomTheDeveloper/math/tree/1cff5c2eb072ce4de1c919ec26d60afdf36c5a88/problems/rsa/lean).

| Module | Theorems and lemmas | Definitions and structures | Git blob |
| --- | ---: | ---: | --- |
| [ToothCases](../../lean/RSA/ToothCases.lean) | 4 | 5 | `af3daa0a1d1e22dd1c6455b9f83a9ba14a70150c` |
| [ToothCatalogue](../../lean/RSA/ToothCatalogue.lean) | 10 | 42 | `6eb6e66e7316612d60159e452b06a479ac354bf4` |
| [ToothCertificate](../../lean/RSA/ToothCertificate.lean) | 14 | 13 | `2ebe7c41f6c8525b3e85bde1aefb3ac8132ce633` |
| [ToothCounts](../../lean/RSA/ToothCounts.lean) | 15 | 29 | `4692503b240bfe6319a5cb3d7825aa36231f0d7d` |
| [ToothGeometry](../../lean/RSA/ToothGeometry.lean) | 17 | 9 | `5a0607b3a5e4c67e443bb44d60fb4bfaf43dc1c2` |
| [ToothIdentities](../../lean/RSA/ToothIdentities.lean) | 18 | 2 | `e6fe481295029ef284d22fd1b58b2a98c479aa2a` |
| [ToothLayers](../../lean/RSA/ToothLayers.lean) | 9 | 2 | `0bfaf4ae7d612a9406e6c0a30d4429857355b1e7` |
| [ToothMidpoint](../../lean/RSA/ToothMidpoint.lean) | 11 | 5 | `633f9871fdce3accd81c53e595f7b2fbd71f8234` |
| [ToothModels](../../lean/RSA/ToothModels.lean) | 8 | 30 | `ecbd55ab89d5710b1e9752542399cbbc0e8c54c9` |
| [ToothPrefix](../../lean/RSA/ToothPrefix.lean) | 13 | 4 | `2c7a4ae093b84fb2a836b86ee2b93406c5cf5c1d` |

## Independent checks

- Python replay output. “Replayed both finite bounds, both false witnesses, 36 row crossings, three full-width controls, 28 supplied labels, and the case-21 initial residue.”
- The three case registers list 45 distinct inputs across the thread’s separate numbering schemes. The first-center controls have six independently rechecked PARI ECPP certificates. [Certificate job](https://github.com/DomTheDeveloper/math/actions/runs/46252996123/job/141315238212).
- The final IEEEtran source produced a three-page US Letter PDF in two pdfLaTeX passes. The verification extracted the text and rendered all pages. [Paper job](https://github.com/DomTheDeveloper/math/actions/runs/46253303078/job/141316194999).
- The two reconstructed geometry figures were regenerated from the Python source. [Figure job](https://github.com/DomTheDeveloper/math/actions/runs/46253559259/job/141317007812).

| Release file | Git blob |
| --- | --- |
| `papers/tooth-midpoint/paper.pdf` | `84a460b1357af3ab31dd97df881d7bd18a450e21` |
| `papers/tooth-midpoint/paper.tex` | `33bd76623e2dfd887efcf4ee926935c33fcef4e2` |
| `papers/tooth-midpoint/paper.md` | `935e090b89c320e2199bec52a65e54f8efd6a47a` |
| `lean/ToothAudit.lean` | `84f1257a50ab0830a52f3c02b54f1eb24812b1c2` |
| `artifacts/tooth-midpoint/midpoint.json` | `36b61372f6c609b6438372cf9331cd549602ae96` |
| `artifacts/tooth-midpoint/prime-certificates.json` | `30ea23b31dd2f67fc7771dbaad04f37953124c25` |
| `code/tooth-midpoint/replay_evidence.py` | `59d11b806ca237d0aae821275fa5764a377cfe12` |

## Proof boundary

The exact all-threshold prefix identity and periodic lower bound for the actual all-power survivors have kernel proofs. The full truncation and intersection argument is proved conditional on the explicit local residue decomposition. The paper gives its counting argument. Universal square-form cutoff and sampling statements have supporting Lean lemmas and recorded derivations in the notebooks. The uniform polynomial-time search properties remain open. [Full claim register](../../lean/TOOTH-FORMULAS.md).

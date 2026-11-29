# Prime-product rows, square forms and the midpoint count

[Formula paper (PDF)](../../papers/tooth-midpoint/paper.pdf) · [TeX](../../papers/tooth-midpoint/paper.tex) · [Markdown](../../papers/tooth-midpoint/paper.md) · [Lean claim register](../../lean/TOOTH-FORMULAS.md) · [Python and notebooks](../../code/tooth-midpoint/)

[Source hashes, kernel build and independent replays](verification.md) · [Axiom report](lean-axioms.txt)

## Evidence

| File | What it records | How to check it |
| --- | --- | --- |
| [tooth-slice-187.png](tooth-slice-187.png) · [erasure-wedge.png](erasure-wedge.png) | Reconstruction of the thread’s ten-row diagram in both orientations and the open region between columns 7 and 11. | [Regenerate both figures](../../code/tooth-midpoint/plot_geometry.py) with Matplotlib. The crossings are computed in rational arithmetic before plotting. |
| [crossings.csv](crossings.csv) | Every rising-row crossing at heights 187 and 191, 18 per height. The first ten rows in the conversation figure contain five per height. The index is an exact reduced fraction. | Generate the rows through the first 101 primes and compare every CSV field. All larger rows start above both heights. |
| [oeis.md](oeis.md) | Sequence definitions and the translation from the thread’s one-based index to the catalogue offset. | Follow the primary OEIS entries. |
| [prime-certificates.json](prime-certificates.json) | Six PARI ECPP certificates for the six factors of the three first-center controls. In suffix order their chain lengths are 46/41, 50/41 and 43/42. | Run the separate PARI verifier below. The certificate's first integer must match its named factor. |
| [three-controls.json](three-controls.json) | Three constructed 2,048-bit products. Each true half-sum is the first integer above the square root. | Multiply each pair and check both neighboring squares and the squared half-gap. |
| [earlier-cases.json](earlier-cases.json) | 27 inputs from the opening, first tooth, parabola and refined-geometry series. The series name disambiguates reused numbers. | The replay checks all 15 supplied labels. A null label means this series did not disclose a factor. |
| [labeled-cases.json](labeled-cases.json) | The later numbered series 1–12 and 19–21. Thirteen supplied labels divide their corresponding N exactly. The records for 12 and 21 contain the blind inputs. | Check each division and cofactor using integers. A repeated case number in an earlier series denotes a different input. |
| [case-21.json](case-21.json) | Initial quadratic depth modulo four and the previously reported finite-segment experiment on case 21. | The replay recomputes the initial residue. The longer iteration counts are historical. |
| [midpoint.json](midpoint.json) | Full RSA-2048 challenge integer, half-sum endpoints, both integer count enclosures, common residue, period and two false witnesses. | Replay both bounds, locate the witnesses on opposite sides, and test their depths modulo 709. |
| [reported-measurements.csv](reported-measurements.csv) | Probe counts and direction AUCs quoted in the discussion. The 0.576 result used within-key normalization that leaked label information. | These are reported measurements. The original random-key records for those particular figures are unavailable in this edition. |
| [first-square.png](first-square.png) · [reverse-strips.png](reverse-strips.png) | Original plots from the two square-form notebooks, with their recorded cohorts and conditional arithmetic bounds. | Open the notebooks under code. Their generation cells state the parameter ranges. |

## Reproduction

From `problems/rsa` run the following command with Python 3 and assertions enabled.

```sh
python3 code/tooth-midpoint/replay_evidence.py
```

With PARI/GP on PATH, run `python3 code/tooth-midpoint/check_primality.py` to verify the six committed certificates independently of generation. [PARI certificate format](https://pari.math.u-bordeaux.fr/dochtml/html/Basic_number_theory.html).

The replay uses the standard library. It recomputes the two midpoint enclosures, both false witnesses, 36 crossings, three first-center controls, the supplied-label divisions and the initial residue for case 21. The plotted square-form cohorts use their own notebooks and optional Python dependencies. The original single-polynomial quadratic-sieve demonstration remains in [quadratic_sieve.py](../../code/tooth-midpoint/quadratic_sieve.py).

## Interpretation

The half-share enclosure concerns candidate counts under every prime-power test with base at most 701 and the stated factor-width hypothesis. The arithmetic gives approximately \(1.41567\times10^{266}\) surviving levels in **each** half and a witness in each of the \(2^{42}\) equal-bisection cells. The residues modulo 709 disqualify the two exhibited witnesses as integer squares. The calculation establishes no factor pair for the public challenge. The [Lean register](../../lean/TOOTH-FORMULAS.md) identifies the formal statements, proof scripts, finite evaluations and remaining general results.

The [factor-error archive](../factor-error/README.md) preserves the original case-21 experiment, held-out measurements and associated paper. The [signed midpoint archive](../signed-midpoints/README.md) contains the harmonic/lattice cohorts, and the [sawtooth index](../sawtooth/README.md) links the earlier ten studies on direction and carries.

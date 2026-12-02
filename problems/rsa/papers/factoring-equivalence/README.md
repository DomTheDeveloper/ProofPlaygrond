# The Factoring-Equivalence Scorecard

Why every "exact cancellation law" for `N = pq` — the collision count, Euler totient, Pillai
gcd-sum, empty-window counts, Dedekind reciprocity, binomial content, the DIST weighted sum —
is the factoring problem in disguise: stated, machine-checked, and bounded below.

- [paper.md](paper.md) — readable write-up (the scorecard table, the three fates, the DIST `N^{1/4}` ceiling, RSA-280 numbers)
- [Lean development](../../lean/projects/factoring-equivalence/) — `RSA.FactoringEquivalence`, 18 theorems: identities, unification, and the matching N^{1/4} + O(log N) lower bounds, axiom-audited
- [DIST atlas](../../code/atlas-maps/dist_atlas.py) + [RSA-280 coverage](../../artifacts/dist-atlas/) — the measured `~2^{-221}` coverage
- Companion: [The Constant-Floor Spectrum, Machine-Checked](../spectrum-lean/)

**Bottom line.** Each observable `Q(N)` is affine in `p+q` (or `p−q`), so knowing `Q` is
equivalent to factoring (forward decode proved in Lean). Evaluating `Q` from `N` alone is the
factoring problem: the observables are either secret-dependent, public-but-exponential, or
public with best-known evaluators at the classical Pollard–Strassen `N^{1/4}` /
Harvey–Hittmeir `N^{1/5+o(1)}` barrier — above GNFS. No sub-barrier evaluator is proved or
claimed. RSA-280 remains unfactored.

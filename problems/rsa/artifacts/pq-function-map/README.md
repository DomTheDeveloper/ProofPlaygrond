# Prime-Pair Function Map data and figures

[Paper](../../papers/pq-function-map/paper.pdf) · [Rerun the experiments](../../code/pq-function-map/) · [Lean proofs](../../lean/RSA/FunctionMap.lean)

| Record | Contents |
| --- | --- |
| [Comparison](comparison.csv) · [Summary](summary.json) | Every supplied numerical claim, its reproduction scope, and the aggregate results. |
| [Named catalogue](catalogue.csv) · [Collisions](collisions.csv) | Formula, tags, exact counts, three statistics and fast inverse for each named row. One example for every row with a collision. |
| [Generated expressions](generated.csv) · [Wider-range collisions](wider-checks.csv) | 10,000 expressions and their measurements. Explicit witnesses for all 179 mixed rows that were initially lossless. |
| [Known-product classes](hint-classes.csv) · [Rounded-norm audit](rounded-hints.csv) | Counts by recovery theorem and 1,000 per-coefficient enclosure checks on the 20,095 pairs. |
| [Midpoint baseline](hint-baseline.csv) | Four disjoint balanced prime bands, scored against the quarter-power tolerance on the rounded norm. The midpoint estimator sees only the product. |
| [First 300](first-300.csv) | Minimum distances from N to q and to p for each product. |
| [All shortest routes](shortest-routes.csv) | All 1,346 products through 5,000, with counts of shortest operation words classified by their root edges. |
| [Blind search](blind-work.csv) · [Balance bins](balance-bins.csv) | Per-input queue work and minimum depth on all 26,807 balanced products through four million, with the six-bin depth profile. |

| Figure | Download |
| --- | --- |
| Information retained across the 100 named functions | [Ranked plot](figures/information-ranked.pdf) · [Every function labelled, four sheets](figures/information-labelled.pdf) |
| The two-by-two grid of dataset-lossless functions | [Grid](figures/lossless-grid.pdf) |
| Minimum steps for each factor | [Scatterplot](figures/minimum-steps.pdf) |
| Work against N with a square-root reference | [Log-log plot](figures/blind-work.pdf) |
| Shortest-route families and distance by factor balance | [Two-panel figure](figures/routes-and-balance.pdf) |

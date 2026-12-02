# Claim register

By **Dom the Developer**.

`Lean checked` means the named theorem is in the exact source set compiled by
the published verifier. A measurement is not promoted to a universal theorem.

| Result | Status | Evidence |
| --- | --- | --- |
| Every shortest route is precisely a permutation of differing bits | Lean checked, all widths | `ReverseRoutes.shortest_iff_permutation` |
| Exactly `h!` distinct shortest vertex sequences | Lean checked, all widths | `ReverseRouteCount.exact_shortest_walk_count` |
| Complete interval has `2^h` vertices and `h*2^(h-1)` edges | Written proof; finite data checked | Paper and `summary.json` |
| Separated endpoint adds one previously absent bit | Lean checked, all widths | `ReverseRoutes.Encoding.separated_extra_bit` |
| Its shortest distance increases by exactly one | Lean checked, all widths | `separated_hamming_primes`, `separated_shortest_path` |
| Unique valid Boolean mask under the prime-product promise | Lean checked, all widths | `ReverseRoutes.Algebra.validMask_iff_canonical`, `validMask_exists_unique` |
| Signed bit-mask expansion is exact | Lean checked, all widths | `signed_mask_identity`, `signed_mask_product_equivalence` |
| First four odd multiplication bits | Lean checked, arbitrary natural operands | `odd_mul_lowFour` |
| Fifth modular partner bit | Lean checked, arbitrary natural operands | `ReverseRoutes.NextStep.fifth_partner_bit_of_odd` |
| Geometric modular partner parameterization in both directions | Lean checked, all widths | `geometric_partner_iff` |
| One free extension bit has exactly one partner bit | Lean checked, all widths | `binary_lift_unique_partner`, `forced_partner_bit_at_every_width` |
| Every odd modular partner map is non-affine at widths at least seven | Lean checked, all such widths | `no_odd_xor_affine_partner` |
| Distinct absorbing terminal trajectories cannot meet | Lean checked, arbitrary state types | `distinct_terminal_orbits_disjoint` |
| Current-word-only decoder for all distinct prime pairs below eight | Lean checked, finite domain | `rawThreeBit_decoder_correct` |
| Decoder uses 17 edges, maximum four steps, 23 words | Lean checked, finite domain | `rawThreeBit_route_statistics` |
| Any competing six-path family needs at least 17 total edges | Lean checked, finite domain | `rawThreeBit_total_edges_lower_bound` |
| 42 successful raw three-bit fixed orders; none in other tested complete families | Complete finite Python audit | `exhaustive_schedules.py`, `order_search.json` |
| Full catalog and explicit path counts | Complete finite Python audit | Builder, data manifests, reproduction logs |
| Minimum finite ANF degrees and held-out accuracies | Exact GF(2) audit and specified finite holdout | `anf_audit/` |
| Fixed ordinary bivariate polynomial degree at least `m-1` on all pairs of `m` primes | Written proof | Paper; no Lean claim |
| Exact three-case formula for partner ANF degree at every width | Resolved in the follow-up by a complete written proof; final Lean links remain | [Follow-up proof and scope](../reverse-route-followup/CLAIMS.md); the original PDF records the earlier conjecture |
| Uniform efficient selector of the correct factor mask | Open | Neither uniqueness, short route length, nor finite fitting proves this |

The full modular partner map takes a *chosen* odd operand as input. Its
nonlinearity theorem does not exclude all product-to-factor algorithms.

The finite decoder's transition table was constructed from known small pairs.
Its runtime input is only the current word; the paper does not infer an
efficient all-width table-generation rule from this finite certificate.

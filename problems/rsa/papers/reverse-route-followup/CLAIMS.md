# Claim register

By **Dom the Developer** · December 2, 2026

The authoritative formal receipt is
[`lean-verification.json`](../../artifacts/reverse-route-followup/lean-verification.json).
It records the exact source hashes, declaration inventory, complete axiom audit,
and both clean compilation and ordinary Lake-build results. Finite solver
searches and Python audits are identified separately.

| Result | Status and scope | Evidence |
| --- | --- | --- |
| Raw four-bit decoder, all 15 pairs, total 54 | Lean checked, complete finite domain and exact aggregate optimum | `ReverseRoutePacking.rawFour_decoder_correct`, `rawFour_aggregate_optimal` in namespace `ReverseRoutePacking` |
| Code-0 four-bit decoder, total 69 | Lean checked, complete finite domain and exact aggregate optimum | `separatedFour_decoder_correct`, `separatedFour_aggregate_optimal` |
| Code-0 five-bit all-shortest disjoint packing is impossible | Lean checked, this encoding and one-bit graph | `FiveBitOptimality.lean`: `separatedFive_all_shortest_impossible` |
| Code-0 five-bit exact optimum is 330 | Lean checked over all disjoint competing one-bit route families with those endpoints | `separatedFive_exact_optimum` |
| Code-26 five-bit decoder, total 318 | Lean checked, all 55 pairs and both-factor recovery | `ReverseRoutePacking.Sentinel.recover26_both_factors`, `aggregate26_optimal` |
| Code-30 five-bit decoder, total 316, 371 words, at most nine steps | Lean checked, all 55 distinct prime pairs below 32 | `ReverseRoutePacking.TopSentinel.recover30_both_factors` and the statistics and route certificates in `TopSentinel.lean` |
| All code-30 routes are individually shortest and mutually disjoint | Lean checked, complete finite domain | `TopSentinel.lean` finite path certificates |
| Exact optimum 316 across all 32 constant codes for 2, odd-prime code fixed to `q-1` | Lean checked, this explicit encoding family and route model | `ReverseRoutePacking.TopSentinel.all_constants_exact_optimum` |
| General top-slot code `c_n=2^n-2` fits and decodes both factors | Lean checked, every `n>=2`, ordered bounded factors | `top_fits_every_width`, `top_unpack_every_width`, `top_packed_injective` |
| General top-slot terminals cannot be prime-product roots | Lean checked, distinct-prime promise | `top_terminals_not_products` |
| Modular partner is an involution and preserves common low-bit prefixes | Lean checked, arbitrary precision under the stated oddness hypotheses | `ReverseRoutes.Structure.partner_involution`, `partner_prefix_isometry` |
| Four modular partner classes under odd multiplicative relabelling | Lean checked for precision at least three | `multiplicative_conjugacy_classes`, `scaling_classes_iff_mod_eight` |
| Exactly four fixed residues for target 1 modulo 8; none otherwise | Lean checked, precision at least three | `exactly_four_fixed_residues`, `partner_has_fixed_point_iff` |
| Counts of remaining two-cycles | Written consequence of the certified fixed-point classification | Paper; no separate formal cardinality theorem claimed |
| Starting the modular-partner transition at `N` stays in the trivial `N,1` orbit | Lean checked, this particular transition | `root_orbit_is_trivial` |
| Multiplicative conjugacy does not select ordinary bounded factors | Lean checked finite counterexample; general limitation explained | `toy_conjugacy_does_not_select_factors` |
| Principal-unit relation, exact translations, involution, parity swapping | Lean checked at arbitrary precision with the module's hypotheses | `PrincipalPartner.lean`, 18 public theorems |
| Explicit ANF evaluation/transform inverse laws, parity/top-coefficient identity, even-weight bound | Lean checked, arbitrary Boolean dimension | `DegreeStructure.lean`: `eval_anf`, `anf_eval`, `top_anf`, `even_weight_degree_bound` |
| Three degree-growth inductions | Lean checked conditional theorems about coefficient-tree recurrences | `even_parameter_growth`, `delayed_once_growth`, `delayed_twice_growth` |
| Exact three-case degree formula for the actual partner map at every width | Complete written proof; not a fully connected Lean theorem | Paper, `degree/degree_theorem.md`, `degree/formal_scope.md` |
| Degree formula matches all odd targets and operands at precisions 3–11 | Exhaustive finite Python audit, 1,398,096 input/output pairs | `degree/exhaustive_degree_audit.json` |
| Further encoding searches and solver SAT/UNSAT reports | Bounded computational measurements | `alternative_results/`, compressed SMT models and hash manifest |
| Top-slot shortest disjoint packing exists for every width | Not established; the four-bit case has a bounded UNSAT result | `alternative_results/n4_sentinel14/result.json`; this negative solver result has no separate Lean obstruction theorem |
| Uniform efficient current-word decoder from `N` to its factors | Open | Finite known-pair synthesis and short paths do not bound general construction or evaluation cost |
| General factoring impossibility or circuit lower bound | Not established | ANF degree is not a lower bound on arbitrary circuit size or algorithmic running time |

The five-bit domain requires `2 <= q < p < 32`, with both factors prime. It
does not assert correct outputs for arbitrary integers or repeated-prime squares.
The transition is an absorbing graph map, not a bijective reversible circuit.
The four multiplicative classes concern modular partner graphs; multiplication
need not preserve the Hamming edges used by the finite decoders.

The missing links for the full ANF formalization are stated explicitly in the
[formal scope note](../../artifacts/reverse-route-followup/degree/formal_scope.md):
affine normalization, bit extraction and the recurrence, the pairing-to-parity
application, and the concrete initial functions for the three inductions.

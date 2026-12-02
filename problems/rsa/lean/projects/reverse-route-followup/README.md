# Lean verification: degree laws and autonomous routes

By **Dom the Developer**.

Lean **4.35.0**, standard library only. The project reuses three foundation
modules from the adjacent `reverse-route-atlas` project through a local Lake
dependency. It does not require Mathlib or a solver trust extension.

```sh
python3 problems/rsa/lean/projects/reverse-route-followup/verify.py --lean /path/to/lean-4.35.0/bin/lean
```

The adjacent `lake` executable is selected automatically; `--lake` can override
it. The verifier compiles exact published sources into `.lake/verification`,
builds the aggregate module, prints and checks the axiom dependencies of every
new public theorem, and also runs the normal `lake build`.

| Module | Main content | Public theorems |
| --- | --- | ---: |
| `SentinelEncoding` | General prime-field encoding and separation | 19 |
| `PackingCore` | One-bit paths, finite route-family checks, current-word routing | 10 |
| `PackingCertificates` | Complete four-bit and code-0 five-bit route witnesses | 38 |
| `FiveBitOptimality` | Forced two-edge detour and exact code-0 optimum 330 | 13 |
| `SentinelLowerBounds` | Constant-code comparisons and the two code-14 obstructions | 20 |
| `SentinelCertificates` | Intermediate code-26 decoder and optimum 318 in its stated class | 20 |
| `TopSentinel` | All-width top-slot encoding, code-30 decoder, all-32 optimum 316 | 26 |
| `TreeStructure` | Modular involution, multiplicative classes, fixed points, trivial root orbit | 42 |
| `PrincipalPartner` | Principal-unit algebra, translations, parity, fixed-point absence | 18 |
| `DegreeStructure` | ANF semantics and parity, conditional degree-growth inductions | 19 |
| **Total** | **225 public theorems; 232 declarations including seven private lemmas** | **225** |

All audited dependencies lie within `propext`, `Quot.sound`, and
`Classical.choice`. The source scan rejects unfinished proofs, new axioms,
`native_decide`, and `bv_decide`. Finite certificates use kernel-checked
evaluation. The [receipt](../../../artifacts/reverse-route-followup/lean-verification.json)
records exact hashes and both build results.

## Main finite recovery and optimality declarations

```text
ReverseRoutePacking.TopSentinel.recover30_both_factors
ReverseRoutePacking.TopSentinel.all_constants_exact_optimum
ReverseRoutePacking.TopSentinel.top_unpack_every_width
ReverseRoutePacking.TopSentinel.top_fits_every_width
ReverseRoutes.Structure.multiplicative_conjugacy_classes
ReverseRoutes.Structure.exactly_four_fixed_residues
```

The exact all-width partner-degree classification has a complete written proof,
but is not yet one fully connected theorem about the original modular bit map.
`DegreeStructure` proves actual ANF semantics and conditional induction results;
it does not assume away the remaining bit-coordinate links. The
[formal-scope note](../../../artifacts/reverse-route-followup/degree/formal_scope.md)
lists them. Finite decoder existence and general encoding correctness do not
prove an efficient all-width factor selector.

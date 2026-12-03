# Recovered RSA conversation sources

By Dom the Developer.

These modules are independent snapshots. The root modules compile individually under Lean 4.35.0. Compile UniformBudget before BatchAccounting, then CoverageContracts, PipelineContracts, ToyCoverage and CorpusCertificates in that order. ExactlyTwoPaths and BitGraphConjecture each carry a standalone copy of their foundations and must be checked separately.

FiniteRestart has two tactic-only compatibility edits for Lean 4.35.0. Its original proof also compiles under Lean 4.19.0. The other files retain the original bytes.

For the three Lean 4.19.0 groups, use the toolchain inside the group. The sieve-cost and sieve-examples groups import unchanged modules from lean/projects/certified-sieves. Include those modules on the search path, compiling them first. The cost and coverage counters count their specified events. The product certificates establish arithmetic identities for their displayed inputs. The fast bit-graph proposition in BitGraphConjecture is an open target.

| Path | Previous source | SHA-256 of published source |
| --- | --- | --- |
| `AsymptoticLimits.lean` | `AsymptoticLimits.lean` | `49a31d1580f9f1566f3b8e9b41e4d84fe89dea55d891c9aa3804034e9fbfaa8e` |
| `BatchAccounting.lean` | `BatchAccounting.lean` | `086ef54dd19bcd8733e6be5d2295e32643cd9c36439ae562e2c99eca6e90978c` |
| `BitGraphConjecture.lean` | `BitGraphConjecture.lean` | `d300a03cbecb380c3322d02b23e774d7899c5b79873618228daefd0e4387b5d3` |
| `CorpusCertificates.lean` | `CorpusCertificates.lean` | `a4e64d0bb5cc5aa74562c73a9a50da9353f3d3576892e03637b33bca950dbca2` |
| `CoverageContracts.lean` | `CoverageContracts.lean` | `1aa4047b41df673f7ad87106a03c47ad6c0c752f9a76699f32f09f70971f2416` |
| `CoverageTransport.lean` | `CoverageTransport.lean` | `6f8d3f13248ebe619f732f12b55d9c4c671b457ed8e5503dcac3933ccfb75627` |
| `ExactlyTwoPaths.lean` | `ExactlyTwoPaths.lean` | `1e634de5a1a28f5c3df6834146b8e581c8c85397498b937fb25fdd26528f84f9` |
| `FiniteRestart.lean` | `FiniteRestart.lean` | `7076b52cad30d91f9eba9164d15efcc44a2224b1a0eb39639ab349f6e2d6afd5` |
| `LargeCostBounds.lean` | `LargeCostBounds.lean` | `56597e85ae9de04f6621586da73815063bbc237e504220a572773c8204c87974` |
| `PeriodicWheelCost.lean` | `PeriodicWheelCost.lean` | `4fca1cfaad9810e92a14273b4f4fb815e383ad9188d555876af6fe997941c1c6` |
| `PipelineContracts.lean` | `PipelineContracts.lean` | `049ac42fb717e838cc81813487def0136be21472e91543829f1dd2dfd39d3f74` |
| `PublishedProducts.lean` | `PublishedProducts.lean` | `e7c73f81c09eff419b008ddb7e01a719a82dda65e69465b633a24924770a2a05` |
| `ToyCoverage.lean` | `ToyCoverage.lean` | `73e24ba12f5928db9995e918a75e3f48f0230fada9fa5d682661bf7d8d290d44` |
| `UniformBudget.lean` | `UniformBudget.lean` | `e5fac5753a1d6f01f4c6cd27ce4485e7c0f62dfcebbb252fdb38a1117e541b52` |
| `UniformComposition.lean` | `UniformComposition.lean` | `a7156e4ae271b6f6375c2b73cc61c8acba8d616a7ba067d93648c68e69edd18b` |
| `recovery-certificates/RecoveredCases.lean` | `recovery-lab-1024.zip / RecoveredCases.lean` | `17c102c1836355b9bf0925d9a75149793de7d96b7c8006428e32de0c1e602f51` |
| `recovery-certificates/RecoveryCertificates.lean` | `recovery-lab-1024.zip / RecoveryCertificates.lean` | `f1411d747b2510556f6aec5beda53e46b71f344a7c439510b1d652c6fa726a70` |
| `recovery-certificates/ResidueReplay.lean` | `recovery-lab-1024.zip / ResidueReplay.lean` | `dc55cec5fa53395a7311bb798480a25fe6f92d35c739c522a18852f27783bb40` |
| `sieve-cost/CostAccounting.lean` | `CostAccounting.lean` | `8d321baf627bb7240e8c3d7ebef64c1a3384bc4db084392f8a0f05de83576b11` |
| `sieve-cost/Sieve/Conjunction.lean` | `certified-sieves.zip / Sieve/Conjunction.lean` | `10aa3bfd7fbaa79054c3b6e8330f34eb849577f892882cb16f70ee6b7fa318fa` |
| `sieve-cost/Sieve/DecisionTree.lean` | `certified-sieves.zip / Sieve/DecisionTree.lean` | `99d65d16f18de00f4afe44290aa69ba791d6497098216f44aefa8acd9b674aee` |
| `sieve-cost/Sieve/Execution.lean` | `certified-sieves.zip / Sieve/Execution.lean` | `d19217a8d767bff7d3d6335a816f96abe4a9c3211923b5e8307da034d635e1bd` |
| `sieve-cost/Sieve/Generator.lean` | `certified-sieves.zip / Sieve/Generator.lean` | `4825948f518b0c8a90d4d71687a32ac072ff85a39315ab974b707338e96ff9a0` |
| `sieve-cost/Sieve/IndexedJoin.lean` | `certified-sieves.zip / Sieve/IndexedJoin.lean` | `061d499a4accdb43d7b3f9c1d0df63aa3f2ab4ad98b9aac018e1222a97435a2b` |
| `sieve-cost/Sieve/Join.lean` | `certified-sieves.zip / Sieve/Join.lean` | `90762e654b64ebea0609c85016870c9e0d5af3b82d19f10817e619561c060da7` |
| `sieve-cost/Sieve/Observation.lean` | `certified-sieves.zip / Sieve/Observation.lean` | `af9859caaa54e5230e0c854c9e7139969394ba3c7a30e01311472f33dcb24927` |
| `sieve-cost/Sieve/Optimizer.lean` | `certified-sieves.zip / Sieve/Optimizer.lean` | `81fc7c63f1cae88f56ed29dc6dad9ae936a28f42b8661af8754fed3b34ad5694` |
| `sieve-cost/Sieve/Order.lean` | `certified-sieves.zip / Sieve/Order.lean` | `40bd09a0fd793b375421490d38cb2f073de81ffa6d3251755d5a401619d19d7f` |
| `sieve-cost/Sieve/ResidueFamily.lean` | `certified-sieves.zip / Sieve/ResidueFamily.lean` | `e6d3d2b9f4b932d2673baf21c87afe3c53424fc2429063a2dd5cb2664aa59d4d` |
| `sieve-cost/Sieve/ResourceCost.lean` | `certified-sieves.zip / Sieve/ResourceCost.lean` | `3f8ebba39855de5e0b0ee45969393cc45793fe437bea9e80b91f7339dc806a4b` |
| `sieve-cost/Sieve/Schedule.lean` | `certified-sieves.zip / Sieve/Schedule.lean` | `6d95efd1957441295c769069efee6b2ff2657dd48f053dbdb1f0a4554d3baa61` |
| `sieve-cost/Sieve/SubsetDP.lean` | `certified-sieves.zip / Sieve/SubsetDP.lean` | `a0d29e7479a80ecf98daeb70e27b97a8232708315e49b8a957e622f668b258d1` |
| `sieve-cost/Sieve/Synthesis.lean` | `certified-sieves.zip / Sieve/Synthesis.lean` | `82d89d2c78d9f441570188b8855f1913c44acd00f8b0f3917c3a397609c7447f` |
| `sieve-examples/BulkDemo.lean` | `Generalized-Arithmetic-Sieves.zip / BulkDemo.lean` | `d133c7c9a529259e5018454dd6be8920201ad28d9fdc8807fc9c4f8f0ac18954` |
| `sieve-examples/Demo.lean` | `Generalized-Arithmetic-Sieves.zip / Demo.lean` | `e1c2ca72f53e1985e9a5cb1b5d7d2f9ab5cb5aa3ba3a1052fac1e942aeda1e8c` |
| `sieve-examples/ReducedDemo.lean` | `Generalized-Arithmetic-Sieves.zip / ReducedDemo.lean` | `d0cc0a502fdecd62f7cce420579b66997528a6afbdfded40e73cd3c8af4540df` |

The original FiniteRestart SHA-256 was `17a65b9354590fcc3ea75c1bdef83752326d6d8882446974df7e582406d38be9`.

## Replay

From this directory run `python3 verify.py --receipt replay.json` with both Lean releases installed in elan. Binary paths can also be supplied through `--lean419` and `--lean435`. The script discovers the checked-in shared sieve sources, uses one Lean thread per process and defaults to two parallel jobs. Its temporary output is disposable. `verification.json` records each source, SHA-256, direct imports, compiler version, and result from a clean run of this script. All 36 recovered modules and their 26 shared dependencies passed.

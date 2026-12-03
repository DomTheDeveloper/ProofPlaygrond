# Sawtooth Search V: preserved PR #244 source variant

Historical source preservation by Dom the Developer, December 2, 2026.

[PR #244](https://github.com/DomTheDeveloper/math/pull/244) was closed without
merging. Its new files were partly included in the additive integration, while
shared paths retained the newer Prime-Pair Function Map versions from PR #239.
This directory preserves the distinct source and audit variants from immutable
commit `10a84e123bec76b40653de0d101f439ed255db84`.

## Scope

The ten original blobs preserve the Sawtooth V regeneration entry point,
partition measurements, sum-geometry plot, route-uniqueness counters,
reproduction script, original documentation, and residue-theorem axiom checks.
The source manifest gives every original path, snapshot path, and Git blob SHA.

The active code remains the newer version. The original FunctionMap proof is
not duplicated: main contains all of its declarations and adds further proofs.
PDFs and existing data tables are not duplicated. The two historical route
counter values are recorded in the manifest with their original source.

## Verification and use

This is a historical source snapshot, not a tested replacement or a fresh
verification record. Blob identity was checked against PR #244. The archived
axiom receipt records that earlier run; it does not certify a new combined build.

The files under `original/` preserve their original relative layout beneath
`problems/rsa/`, but this is a partial source snapshot. Its reproduction script
expects the complete original checkout and should not be run in this directory.
Use the immutable source commit for a full historical reproduction. No Python
run or Lean recompilation was performed during this preservation.

# Master checker resume-cache review

By Dom the Developer.

## Finding and fix

The previous resume rule compared a module's source and object hashes and the object hashes of its direct local imports. That did not bind an import-only module to the transitive sources under which it was compiled. For a chain `Master → Bridge → Leaf`, rebuilding `Bridge` could produce the same object bytes after `Leaf` changed. Comparing only `Bridge`'s object hash then allowed `Master` to reuse a compilation from the earlier closure.

`check_master.py` now records a recursive SHA-256 fingerprint for each successful module compilation. It includes the module name, source hash, object hash, environment fingerprint, and the fingerprints of its direct local imports. Each child's fingerprint already includes that child's dependencies. A changed leaf therefore changes every ancestor's fingerprint even if an intermediate object remains byte-identical.

The environment fingerprint includes the compiler's complete version string, the dependency-path list, and SHA-256 digests of the root `lean-toolchain` and `lake-manifest.json` files. File absence is represented explicitly, so creating or removing a pin file also invalidates reuse. A normal pinned dependency change is detected without hashing the entire Mathlib object tree.

A cached record must match both its current dependency fingerprints and its recomputed complete fingerprint, in addition to the existing source/object checks. The receipt schema is explicitly `local-import-closure-sha256-v1`. Receipts without that schema or the environment fingerprint, and individual records without the new lineage fields, are not upgraded by inference: the affected compilations are rerun. A reused object is also checked for modification during cache validation.

This gives an induction over the local import order: a leaf is reused only from a matching successful receipt; an importer is reused only when its own inputs and each already-validated dependency's entire local closure match. A recompiled dependency whose validated inputs and output return to their previous state can safely permit its importer to reuse a matching record.

## Regression evidence

The standalone harness is `tests/test_check_master_resume.py`, using only Python's standard library and a deterministic compiler stub. The stub deliberately keeps import-only output bytes unchanged when imported sources change. It tests the cache control flow without compiling any Lean proof.

All **12** cases passed in **3.607 seconds**. They cover unchanged-cache reuse, transitive changes through identical intermediate objects, source changes with identical output objects, corrupted and missing objects, missing local imports despite cached objects, legacy receipts, missing lineage fields, changed compiler identity, changed manifest content, manifest creation/removal, and toolchain-file digest changes that leave the stripped version pin unchanged.

The exact tested source hashes, complete case names and execution status are saved in [checker-resume-regression.json](checker-resume-regression.json); the actual test output is [checker-resume-regression.log](checker-resume-regression.log). Run the harness from the repository root:

```sh
PYTHONDONTWRITEBYTECODE=1 python -m unittest discover -s lean/tests -p 'test_check_master_resume.py' -v
```

The harness also checks that skipping the axiom audit leaves `success` false and `axiom_audit` equal to `not_run`. These driver tests are separate evidence from the full master proof compilation and axiom audit.

## Trust boundary and the running build

The fix binds the entire **local import closure** and normal pinned dependency configuration. External dependency artifacts are assumed to match the pinned package versions. Their provenance is separately recorded in `dependency-pins.json`; this change does not hash every external object or toolchain binary. Sources, pin files and the output directory must remain stable while a checker invocation owns them; per-source before/after checks do not make arbitrary concurrent rewrites safe.

An invocation that already loaded the previous checker continues using its loaded code. Its older receipts lack the new schema and environment fingerprint and will therefore not be trusted for future resume by this revised checker. The currently running full closure used fresh compilation records, so the deficient resume branch was not used by that proof certificate. No Lean source was changed as part of this cache review.

# RSA research record

**Dom the Developer**

Canonical page: <https://domthedeveloper.com/math/problems/rsa/artifacts/research-record/>

This archive preserves **65 original research files, 568,342 bytes**: 22 proof or status notes, 20 Python sources, and 23 JSON fixtures or result records. The original files are copied byte for byte with their relative directory structure intact. This README, the HTML index, and the manifest are publication material added around that record.

The completed work consists of mathematical results under stated hypotheses, generic implementations, bounded checks, synthetic input generation, and analytical cost calculations. **No N-only RSA factor recovery was run in this record.** It contains no demonstrated higher-bit RSA recovery scaling result.

## Read the archive

- [Browse all 65 files](index.html#files).
- [SHA-256 inventory, provenance, and per-file status](manifest.json).
- [Five generated 1024-bit products](round_xiii/generated_inputs/public_products.json), [generation-known answers](round_xiii/generated_inputs/generator_answers.json), and [generation receipt](round_xiii/generated_inputs/generation_receipt.json).
- [Supplied-factor analytical cost note](supplied_factor_cost_analysis.txt) and [recorded counts](supplied_factor_cost_counts.json).
- [Historical implementation audit](round_xii/implementation_audit.txt).

| Material | Qualification |
| --- | --- |
| Rounds VI–XII mathematics | Proof statements retain their original hypotheses, including supplied data and conditional evaluators. No novelty or proof-assistant verification is claimed. |
| Existing verifier results | These are historical execution records. Archival preparation did not rerun their assertions or timing experiments. |
| Proof-only notes | Round VII additional proofs, floor-moment closure, analytical portions of the Round IX synthesis, and the periodic-cover bound do not acquire an execution claim by appearing here. |
| Generated RSA inputs | Five products have 1024-bit moduli and 512-bit factors. The receipt records cryptography 50.0.0 RSA key generation and arithmetic checks. No independent primality certificates were produced. |
| Stored factors | These are answers obtained during generation. Recovery is `not_run`; success, failure, timeout, and runtime fields remain unmeasured, not zero-success completed trials. |
| Supplied-factor counts | Exact analytical candidate counts use those supplied answers. They are not observed recovery runtimes; the record has `recovery_runs: 0`. |

## Provenance and reproduction

The manifest records each original relative path, byte count, SHA-256 digest, provenance, and status. All **23 historical references to source or fixture file hashes** match the archived bytes. Six further Round X digests describe computed results without standalone output files; they are not missing source hashes.

Three historical result files do not contain a source hash: Round VIII approximation, Round VIII audit, and Round X residue observations. The manifest records their present bytes without retroactively changing those result records. The supplied-factor counts likewise have an analytical derivation but no standalone calculation script or original source hash.

Keep the directory layout intact: the Round XII truncated-minor verifier loads the Round XI joint-observation verifier through their shared parent directory. Existing scripts may overwrite the result JSON beside them when rerun, so use a working copy to preserve this historical snapshot. A fresh random-input generation run will produce a new dataset; the saved fixtures and receipt identify the original five products.

## Missing and aborted work

- The Round X global polynomial-profile result explicitly reports that its companion proof note is unavailable. Its code and result JSON are present.
- Round XI recursive moments has code and results, but no separate companion proof file in the audited inventory.
- `toy_application_check/small_integer_controls.py` was not created: its proposed creation was aborted before dispatch. No corresponding recovery experiment resulted.
- `collective_evaluation/collective_evaluation_report.txt` was not created. The actual component files are published at the canonical experiment location below.
- The extra noninteger-input guard for the periodic-profile verifier was aborted before dispatch. The original integer-fixture implementation subsequently passed its recorded checks; comprehensive noninteger rejection is not claimed.

The Round XII implementation audit is an earlier snapshot. Its statement that that audit generated no RSA inputs predates the later creation of the five Round XIII fixtures.

## Separate polynomial-evaluation component

The three original collective-evaluation files have one canonical location: [the collective-evaluation experiment](../../experiments/collective-evaluation/). They are **not duplicated in these 65 files**. That experiment evaluates polynomials over the fixed prime 998244353; 256–2048 denotes evaluation-point counts, not RSA modulus bit lengths. Its full independent Horner verification remains quadratic.

This archive does not assert that the collective-evaluation record is identical to, replaces, or reproduces the pre-existing batched-evaluation project. The component evidence and historical research archive retain separate scopes.

The original upload, Python caches, and later work directories are excluded from this snapshot. Publication byline: **Dom the Developer**.

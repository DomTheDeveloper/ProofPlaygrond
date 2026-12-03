# Preserved RSA Lean sources

By Dom the Developer.

The archive contains all **626 Lean source paths** and **98 build files** from
`problems/rsa/` at commit `e30075d91d3fca4964ad22962b899d90fd94ccc8`.
Original path `problems/rsa/X` maps to `lean/archive/rsa/X`. The 626 paths
contain 560 distinct Lean source texts. The semiprime supplement uses a relative
symlink outside the RSA tree. Its archive entry contains the target file's
bytes so it can be opened at the archived path.

The [current file inventory](../audit/rsa-source-snapshot.json) records SHA-256
digests and the original link target. From the repository root run
`python lean/audit/verify_rsa_snapshot.py` to verify the archive. Add
`--compare-sources` to check both trees when the source matches the recorded revision.
The [earlier inventory](../audit/source-manifest.json) identifies the 483 Lean
sources and 75 build files at `5a551c3e328ff432b8ea5e566426f34a97748a98`.

These files retain their original project import roots. They are not all
simultaneously importable: earlier projects may define different versions of
the same declaration, use different Lean versions, or require additional
dependencies. Historical trust shortcuts, if present, remain historical source
and are excluded from the active master proof chain. No blanket verification
claim is made for this directory.

Use the active `Master.lean` import graph and its exact verification receipt to
identify what this consolidation actually checks. The original files under
`problems/rsa/` remain available as the publication references.

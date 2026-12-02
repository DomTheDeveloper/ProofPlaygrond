# Preserved RSA Lean sources

By Dom the Developer.

This directory preserves the 483 `.lean` files in the RSA subtree of repository
commit `5a551c3e328ff432b8ea5e566426f34a97748a98`, and the available toolchain,
Lake and dependency-manifest files. Original path `problems/rsa/X` maps to
`lean/archive/rsa/X`. The SHA-256 source manifest is in
`../audit/source-manifest.json`.

These files retain their original project import roots. They are not all
simultaneously importable: earlier projects may define different versions of
the same declaration, use different Lean versions, or require additional
dependencies. Historical trust shortcuts, if present, remain historical source
and are excluded from the active master proof chain. No blanket verification
claim is made for this directory.

Use the active `Master.lean` import graph and its exact verification receipt to
identify what this consolidation actually checks. The original files under
`problems/rsa/` remain available as the publication references.

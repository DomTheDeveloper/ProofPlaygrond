# Preserved RSA Lean sources

By Dom the Developer.

At source commit `e30075d91d3fca4964ad22962b899d90fd94ccc8`, the RSA directory contains
626 Lean paths and 98 additional Lake configuration, dependency manifest, and
toolchain files. The count of Lean paths includes one `lakefile.lean`.
Each path `problems/rsa/X` maps to `lean/archive/rsa/X`. The source symlink
`lean/projects/gcd-sunflowers/supplement/Semiprimes.lean` points outside the
RSA subtree. Its archive entry contains the tracked target's proof text.

From the repository root, run `python3 lean/check_rsa_archive.py HEAD` to
compare the two trees in a committed revision. The check compares resolved Git
blob IDs and modes and reports missing, changed, or extra paths. The
[earlier SHA-256 manifest](../audit/source-manifest.json) records the separate
483-source snapshot at `5a551c3e328ff432b8ea5e566426f34a97748a98`.

The individual projects retain their own import roots and toolchain pins.
Use their receipts and the master import graph to determine which proof sources
have compiled together.

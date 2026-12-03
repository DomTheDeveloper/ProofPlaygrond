# Verified source checkpoint

Author: Dom the Developer

This directory preserves the exact eight Lean source files from the earlier
successful verification, before concurrent changes landed on main.

**Base commit:** ddc71fcd32464ac1d617a410733ac96b291c2502 in
[DomTheDeveloper/math](https://github.com/DomTheDeveloper/math).

The earlier run compiled the four proof modules, checked the modified entry
points, audited 69 named theorems, and passed 4,112 integer grid cases plus two
special examples. All observed theorem axioms were among propext,
Classical.choice and Quot.sound, with warnings treated as errors.

The source hashes are listed in the enclosing
[verification summary](../verification-summary.json). After the execution
environment became unavailable, the historical entrypoints, polynomial module
and audit source were recovered from saved Git blobs and checked against the
previously recorded SHA-256 hashes. The remaining proof and test files were
unchanged and have the same recorded hashes.

## Reproduce the historical checkpoint

Use a separate checkout of the exact base commit above. Overlay this
directory's lean/ files onto that checkout's lean/ directory. Then run:

~~~sh
lake exe cache get
lake build Master
lake env lean -DwarningAsError=true Research/BetterAudit.lean
lake env lean -DwarningAsError=true --run Research/CompressionSearchTests.lean
~~~

These commands run from the complete checkout's lean/ directory, not from this
partial archive in isolation. Lean is pinned to 4.35.0 and Mathlib to
56a005855ea17e0b0958f73ec801ae140b0a1679.

This is a historical checkpoint. Its commentary describes the analytic bridge
status at that time. Current main subsequently proved both general bridges,
the rate hierarchy and additional foundations. The current release preserves
those additions in its root better.lean. Do not overlay this historical
checkpoint on current main; use its stated base for faithful reproduction.

The final combined current-main replay did not complete. See the enclosing
summary for the timeout and interrupted-session details. Detailed raw local
logs could not be uploaded after the execution environment was lost.

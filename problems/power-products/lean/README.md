# A Counterexample for Perfect-Power Products

[Main Lean source](FormalConjectures/OEIS/343881.lean) · [Original project at this revision](https://github.com/DomTheDeveloper/formal-conjectures/tree/7db1d1a3347619a7c3f5d0662c43d77ed47e130e)

The checked-in topic sources use the directory layout of the original Lean project.

## Checking local edits

Run these commands from this directory. The checkout supplies the pinned Lean toolchain, Mathlib, and the shared Formal Conjectures modules.

```sh
local_sources="$PWD"
checkout="$(mktemp -d)"
git clone --no-checkout https://github.com/DomTheDeveloper/formal-conjectures.git "$checkout"
git -C "$checkout" checkout --detach 7db1d1a3347619a7c3f5d0662c43d77ed47e130e
cp -R "$local_sources/FormalConjectures/." "$checkout/FormalConjectures/"
cd "$checkout"
lake exe cache get
lake build 'FormalConjectures.OEIS.«343881»'
```

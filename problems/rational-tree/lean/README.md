# A Shortest-Path Tree of the Rationals

[Main Lean source](FormalConjectures/OEIS/226247.lean) · [Original project at this revision](https://github.com/DomTheDeveloper/formal-conjectures/tree/f14200cfbd7a5b23839ce72e69eb99d2df603b20)

The checked-in topic sources use the directory layout of the original Lean project.

## Checking local edits

Run these commands from this directory. The checkout supplies the pinned Lean toolchain, Mathlib, and the shared Formal Conjectures modules.

```sh
local_sources="$PWD"
checkout="$(mktemp -d)"
git clone --no-checkout https://github.com/DomTheDeveloper/formal-conjectures.git "$checkout"
git -C "$checkout" checkout --detach f14200cfbd7a5b23839ce72e69eb99d2df603b20
cp -R "$local_sources/FormalConjectures/." "$checkout/FormalConjectures/"
cd "$checkout"
lake exe cache get
lake build 'FormalConjectures.OEIS.«226247»'
```

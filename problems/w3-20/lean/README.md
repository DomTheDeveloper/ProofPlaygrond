# A Coloring for the Bound W(3,20) ≥ 389

[Main Lean source](FormalConjectures/GreensOpenProblems/Green14FastKernel20.lean) · [Original project at this revision](https://github.com/DomTheDeveloper/formal-conjectures/tree/c81b931c9bc70203dc1a687a1381957d6c3e167e)

The checked-in topic sources use the directory layout of the original Lean project.

## Checking local edits

Run these commands from this directory. The checkout supplies the pinned Lean toolchain, Mathlib, and the shared Formal Conjectures modules.

```sh
local_sources="$PWD"
checkout="$(mktemp -d)"
git clone --no-checkout https://github.com/DomTheDeveloper/formal-conjectures.git "$checkout"
git -C "$checkout" checkout --detach c81b931c9bc70203dc1a687a1381957d6c3e167e
cp -R "$local_sources/FormalConjectures/." "$checkout/FormalConjectures/"
cd "$checkout"
lake exe cache get
lake build 'FormalConjectures.GreensOpenProblems.Green14FastKernel20'
```

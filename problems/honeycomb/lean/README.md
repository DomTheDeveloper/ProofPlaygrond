# Contacts on the Honeycomb Lattice

[Main Lean source](Scratch/A263135Final.lean) · [Original project at this revision](https://github.com/DomTheDeveloper/formal-conjectures/tree/6ad03f2a0fa5de81c0ed08fd0fc38a42f12513b7)

The proof of the even-index formula ends at `OeisA263135.conjecture_solved`. The pinned checkout supplies the catalog definitions.

## Checking local edits

Run these commands from this directory. The checkout supplies the pinned Lean toolchain, Mathlib, and the shared Formal Conjectures modules.

```sh
local_sources="$PWD"
checkout="$(mktemp -d)"
git clone --no-checkout https://github.com/DomTheDeveloper/formal-conjectures.git "$checkout"
git -C "$checkout" checkout --detach 6ad03f2a0fa5de81c0ed08fd0fc38a42f12513b7
cp -R "$local_sources/Scratch/." "$checkout/Scratch/"
cd "$checkout"
lake exe cache get
lake build 'A263135ScratchAudit'
```

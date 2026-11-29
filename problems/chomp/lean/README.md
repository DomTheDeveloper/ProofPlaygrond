# Three Opening Bites in Chomp

[Main Lean source](FormalConjectures/Paper/ChompThreeOpenings.lean) · [Original project at this revision](https://github.com/DomTheDeveloper/formal-conjectures/tree/5e3e3cefa5abf2f2727bd12454617e03d3a5a14a)

The source establishes legality, distinctness, and the implication from the three losing-position certificates. The certificate design is in the [proof plan](notes/FORMAL_PROOF_PLAN.md).

## Checking local edits

Run these commands from this directory. The checkout supplies the pinned Lean toolchain, Mathlib, and the shared Formal Conjectures modules.

```sh
local_sources="$PWD"
checkout="$(mktemp -d)"
git clone --no-checkout https://github.com/DomTheDeveloper/formal-conjectures.git "$checkout"
git -C "$checkout" checkout --detach 5e3e3cefa5abf2f2727bd12454617e03d3a5a14a
cp -R "$local_sources/FormalConjectures/." "$checkout/FormalConjectures/"
cd "$checkout"
lake exe cache get
lake build 'FormalConjectures.Paper.ChompThreeOpenings'
```

# Spanning-Tree Leaves and Local Independence

[Main Lean source](ProofAudit/2_complete.lean) · [Original project at this revision](https://github.com/DomTheDeveloper/formal-conjectures/tree/bb22eb0e9cf492f21676ea4e3f5d0d3edebf08ff)

The complete proof combines the incidence bound with the spanning-tree bound in `conjecture2_complete`.

## Checking local edits

Run these commands from this directory. The checkout supplies the pinned Lean toolchain, Mathlib, and the shared Formal Conjectures modules.

```sh
local_sources="$PWD"
checkout="$(mktemp -d)"
git clone --no-checkout https://github.com/DomTheDeveloper/formal-conjectures.git "$checkout"
git -C "$checkout" checkout --detach bb22eb0e9cf492f21676ea4e3f5d0d3edebf08ff
cp -R "$local_sources/ProofAudit/." "$checkout/ProofAudit/"
cd "$checkout"
lake exe cache get
lake build FormalConjecturesUtil
mkdir -p .lake/build/lib/lean/ProofAudit
for unit in 2_counting_core 2_local_choice 2_double_count 2_positive 2_average_pair 2_ls_bridge 2_double_star 2_double_star_degrees 2_tree_leaves 2_tree_bound 2_complete; do
  lake env lean -o ".lake/build/lib/lean/ProofAudit/$unit.olean" "ProofAudit/$unit.lean"
done
```

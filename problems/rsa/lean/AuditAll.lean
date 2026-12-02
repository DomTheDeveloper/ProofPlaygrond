import RSA
import Lean

/-!
# Complete shared-library axiom audit

By Dom the Developer.

Audit every theorem constant whose defining module is `RSA` or `RSA.*`,
including private and generated support theorems. Selecting by defining
module also includes modules whose declarations use a different namespace.
This closes the gap left by a manually maintained list of theorem names.

Run with the pinned compiler: `lake env lean AuditAll.lean`.
The audit fails if a proof depends on an axiom outside the three standard
logical dependencies below, or if no theorem was selected.
-/

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (name, info) in env.constants.toList do
    if info.isTheorem then
      if let some idx := env.getModuleIdxFor? name then
        let source := env.header.moduleNames[idx.toNat]!.toString
        if source == "RSA" || source.startsWith "RSA." then
          names := names.push name
  names := names.qsort (fun a b => a.toString < b.toString)
  if names.isEmpty then
    throwError "The shared-library axiom audit selected no theorems."
  for name in names do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unapproved axiom dependencies for {name}: {unexpected}"
    logInfo m!"AUDIT {name}: {axioms}"
  logInfo m!"AUDIT_COMPLETE {names.size} theorem constants; all dependencies approved."

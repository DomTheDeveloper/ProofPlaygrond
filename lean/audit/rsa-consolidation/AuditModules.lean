import RSA
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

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
  for i in [:env.header.modules.size] do
    let source := env.header.modules[i]!.module.toString
    if source == "RSA" || source.startsWith "RSA." then
      for name in env.header.moduleData[i]!.constNames do
        if let some idx := env.getModuleIdxFor? name then
          if idx.toNat == i && ((env.find? name).any fun info => info.isTheorem) then
            names := names.push name
  names := names.qsort (fun a b => a.toString < b.toString)
  let reference := env.constants.fold (init := (#[] : Array Name)) fun acc name info =>
    if !info.isTheorem then acc else
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      let source := env.header.moduleNames[idx.toNat]!.toString
      if source == "RSA" || source.startsWith "RSA." then acc.push name else acc
  unless names == reference.qsort (fun a b => a.toString < b.toString) do
    throwError "Module scan and original defining-module selection disagree"
  IO.println s!"NAME_SET_MATCH {names.size}"
  if names.isEmpty then
    throwError "The shared-library axiom audit selected no theorems."
  for name in names do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unapproved axiom dependencies for {name}: {unexpected}"
    IO.println s!"AUDIT {name}: {axioms}"
  logInfo m!"AUDIT_COMPLETE {names.size} theorem constants; all dependencies approved."

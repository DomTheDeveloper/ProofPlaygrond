import Certificates
import Lean

/-! By Dom the Developer. Audit every theorem in the selected modules,
including private/generated helpers, and follow axiom dependencies transitively. -/

open Lean Elab Command in
run_elab do
  let environment ← getEnv
  let modules : Array String := #["AffineScanRecurrence", "SignatureLists", "TranslatedIsometry", "KernelResidueCertificate", "DyadicOrbitIsometry", "DyadicMatrixBridge", "DyadicReturnCriterion", "DyadicReturnTimes", "DyadicValuationPeriod", "DyadicAllReturns", "DyadicOrbitReduction", "DyadicIndexDistance", "DyadicValuationAlgebra", "DyadicIndexValuation", "DyadicFullCycle", "DyadicPeriodBounds"]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut selected : Array Name := #[]
  for (declaration, information) in environment.constants do
    if information.isTheorem then
      if let some index := environment.getModuleIdxFor? declaration then
        let moduleName := environment.header.moduleNames[index.toNat]!.toString
        if modules.contains moduleName then
          selected := selected.push declaration
  if selected.isEmpty then
    throwError "No theorem declarations found for the new mathematical certificates."
  selected := selected.qsort (fun a b => a.toString < b.toString)
  for declaration in selected do
    let dependencies ← collectAxioms declaration
    let unexpected := dependencies.filter (fun dependency => !allowed.contains dependency)
    unless unexpected.isEmpty do
      throwError "Unexpected axiom dependency for {declaration}: {unexpected}"
    logInfo m!"AUDIT {declaration}: {dependencies}"
  logInfo m!"AUDIT_COMPLETE {selected.size} theorem constants; approved dependencies only."

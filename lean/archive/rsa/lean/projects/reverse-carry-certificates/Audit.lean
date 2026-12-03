import ReverseCarryCertificates
import Lean

/-! By Dom the Developer. Audit every theorem constant defined by this project,
including generated and private dependencies, and explicitly print its terminal
results. An unapproved dependency fails the command instead of merely printing.
-/

#print axioms ReverseCarryCertificates.exact_product_iff_reduced_square_certificate
#print axioms ReverseCarryCertificates.binary_box_carry_count
#print axioms ReverseCarryCertificates.euclideanSteps_8192
#print axioms ReverseRoutes.CompressedCount.floorSum_transpose
#print axioms ReverseRoutes.CompressedCount.floorSumEval_eq
#print axioms ReverseRoutes.CompressedCount.rectangleCount_eq_floorSumEval
#print axioms ReverseRoutes.CompressedCount.floorSumStages_8192
#print axioms ReverseRoutes.CompressedCount.floorSumEval_stages_step

open Lean Elab Command in
run_elab do
  let env ← getEnv
  let modules := #["CarryAlgebra", "CarrySpacing", "FloorSumNormalization",
    "FloorSumRecurrence", "EuclideanDescent", "FloorSumEvaluator", "FloorSumCost",
    "ReverseCarryCertificates"]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (name, info) in env.constants.toList do
    if info.isTheorem then
      if let some idx := env.getModuleIdxFor? name then
        if modules.contains env.header.moduleNames[idx.toNat]!.toString then
          names := names.push name
  names := names.qsort (fun a b => a.toString < b.toString)
  if names.isEmpty then
    throwError "The project axiom audit selected no theorems."
  for name in names do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter (fun axiomName => !allowed.contains axiomName)
    unless unexpected.isEmpty do
      throwError "Unapproved axiom dependencies for {name}: {unexpected}"
    logInfo m!"AUDIT {name}: {axioms}"
  logInfo m!"AUDIT_COMPLETE {names.size} theorem constants; all dependencies approved."

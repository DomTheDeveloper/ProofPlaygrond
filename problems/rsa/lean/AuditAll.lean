import RSA
import Lean

/-! By Dom the Developer. Complete theorem-axiom audit of the shared core. -/
open Lean Elab Command in
run_elab do
  let environment ← getEnv
  let modules : Array String := #["RSA", "RSA.Carries", "RSA.ClassNumberCertificates", "RSA.ClassNumberMoments", "RSA.CongruenceOfSquares", "RSA.CoverageCore", "RSA.CutoffArithmetic", "RSA.CutoffEvaluator", "RSA.FiniteEvidence", "RSA.FixedCutoffReach", "RSA.HurwitzPrefixRank", "RSA.ImplicitRank", "RSA.Isolation1000", "RSA.MiddleBits", "RSA.MidpointInformation", "RSA.Pascal", "RSA.PrefixScores", "RSA.ProductHulls", "RSA.Questions", "RSA.Restoration", "RSA.Sawtooth", "RSA.SubgroupSumBarrier", "RSA.ToothCases", "RSA.ToothCatalogue", "RSA.ToothCertificate", "RSA.ToothCounts", "RSA.ToothGeometry", "RSA.ToothIdentities", "RSA.ToothLayers", "RSA.ToothMidpoint", "RSA.ToothModels", "RSA.ToothPrefix", "RSA.WindowGeometry"]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut selected : Array Name := #[]
  for (declaration, information) in environment.constants do
    if information.isTheorem then
      if let some index := environment.getModuleIdxFor? declaration then
        if modules.contains environment.header.moduleNames[index.toNat]!.toString then
          selected := selected.push declaration
  if selected.isEmpty then
    throwError "No shared-core theorems found."
  selected := selected.qsort (fun a b => a.toString < b.toString)
  for declaration in selected do
    let dependencies ← collectAxioms declaration
    let unexpected := dependencies.filter (fun dependency => !allowed.contains dependency)
    unless unexpected.isEmpty do
      throwError "Unexpected axiom dependency for {declaration}: {unexpected}"
    logInfo m!"AUDIT {declaration}: {dependencies}"
  logInfo m!"AUDIT_COMPLETE {selected.size} theorem constants; approved dependencies only."

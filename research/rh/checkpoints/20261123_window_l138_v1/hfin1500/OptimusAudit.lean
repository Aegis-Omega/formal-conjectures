import CvSDiagL138OneV1
import WeilPrimeDistanceBandsV1
import OptimusCharacterLedger
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env := (← getEnv).setExporting false
  for root in [`AEGIS.CvSDiagL138V1.diag_mem_one,
               `AEGIS.WeilPrimeDistanceBandsV1.prime_support_disjoint,
               `AEGIS.OptimusCharacterLedger.supported_class_eq_character_average] do
    let mut pending := [root]
    let mut seen : NameSet := {}
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing transitive declaration {n}"
      let mod := (env.getModuleIdxFor? n).map (fun i => env.header.modules[i.toNat]!.module)
      if mod.any (fun m => (m.toString.toLower.contains "alpoge") ||
          m.toString.contains "WeilRHImpliesFinalSign") ||
          [`sorryAx, `Lean.ofReduceBool, `RiemannHypothesis, `riemannHypothesis].contains n then
        throwError "Unexpected transitive reference {n} in {mod}"
      pending := ci.getUsedConstantsAsSet.toList ++ pending
      if let .inductInfo info := ci then
        pending := info.ctors ++ pending
    let axioms ← collectAxioms root
    for n in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throwError "Unexpected axiom {n}"
    logInfo m!"{root}: audited {seen.toList.length} declarations. Axioms: {axioms.toList}"

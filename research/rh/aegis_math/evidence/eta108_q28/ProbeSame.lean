import AegisEtaSevenV1
open Lean in
run_cmd do
  let env ← getEnv
  let n := `AegisERH.EtaRay108.same
  let some ci := env.constants.map₁[n]? | throwError "missing"
  IO.println s!"FP\t{n}\t{hash ci.type}\t{hash (ci.value? (allowOpaque := true))}"
  IO.println s!"DEPS\t{String.intercalate "," ((ci.getUsedConstantsAsSet.toList.map toString).toArray.qsort (· < ·)).toList}"

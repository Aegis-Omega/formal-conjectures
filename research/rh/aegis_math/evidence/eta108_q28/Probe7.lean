import AegisEtaWeightsV1
open Lean in
run_cmd do
  let env ← getEnv
  IO.println s!"closure of AegisEtaWeightsV1: {env.header.moduleNames.size} modules"
  for n in [`Real.instStarOrderedRing, `StarOrderedRing.toExistsAddOfLE, `instStarRingReal,
            `AddGroup.existsAddOfLE, `instDistribLatticeOfLinearOrder, `CommRing.toNonUnitalCommRing] do
    let owner := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
    IO.println s!"{n} present={env.contains n} owner={owner}"
  for m in [`Mathlib.Algebra.Order.Star.Real, `Mathlib.NumberTheory.LSeries.Dirichlet] do
    IO.println s!"module {m} in closure={(env.getModuleIdx? m).isSome}"

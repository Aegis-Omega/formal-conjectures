import AegisBrauerPrimesV1
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := env.header.moduleNames
  let datas := env.header.moduleData
  IO.println s!"loaded {names.size} dirichlet={names.contains `Mathlib.NumberTheory.LSeries.Dirichlet} const={env.contains `ArithmeticFunction.one_eq_delta}"
  for i in [0:names.size] do
    for imp in datas[i]!.imports do
      if imp.module == `Mathlib.NumberTheory.LSeries.Dirichlet then
        IO.println s!"{names[i]!} imports Dirichlet: {repr imp}"

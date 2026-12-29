import Mathlib.NumberTheory.LSeries.Dirichlet
open Lean in
run_cmd do
  let env ← getEnv
  IO.println s!"Dirichlet closure has Mathlib.Algebra.Order.Star.Real: {(env.getModuleIdx? `Mathlib.Algebra.Order.Star.Real).isSome}"

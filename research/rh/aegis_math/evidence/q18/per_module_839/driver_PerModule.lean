import Lean4Lean.Replay
open Lean
def isBase (m : Name) : Bool :=
  [`Init, `Lean, `Std, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible].contains m.getRoot
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["list", root] =>
    Lean.withImportModules #[{module := root.toName}] {} (trustLevel := 0) fun env => do
      for m in env.header.moduleNames do
        unless isBase m do IO.println m
  | ["check", m] =>
    let n ← Lean4Lean.Replay.replayFromImports m.toName (verbose := true)
    IO.println s!"L4L_MODULE_OK {m} added={n}"
  | _ => throw <| IO.userError "usage"

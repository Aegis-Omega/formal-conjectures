import Lean4Lean.Skip
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | m :: skips =>
    let skip : NameSet := skips.foldl (fun s n => s.insert n.toName) {}
    let n ← Lean4Lean.ReplaySkip.replayFromImports m.toName (verbose := true) (skip := skip)
    IO.println s!"L4L_MODULE_OK {m} added={n} native={skips}"
  | _ => throw <| IO.userError "usage"

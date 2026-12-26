/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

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

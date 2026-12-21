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

import Lean4Lean.TypeChecker
open Lean Meta

def runTC (lps : List Name) (x : Lean4Lean.TypeChecker.M α) : MetaM α := do
  let env := (← getEnv).toKernelEnv
  match x.run env (lctx := ← getLCtx) (lparams := lps) with
  | .ok a => pure a
  | .error e => throwError "L4L_KERNEL_ERROR {(← (Kernel.Exception.toMessageData e {}).toString)}"

def go (n : Name) (mode : String) : MetaM Unit := do
  let ci ← getConstInfo n
  let lps := ci.levelParams
  if mode == "whole" then
    let t ← runTC lps (Lean4Lean.TypeChecker.checkType ci.value!)
    IO.println s!"WHOLE_INFER_OK"; (← IO.getStdout).flush
    let ok ← runTC lps (Lean4Lean.TypeChecker.isDefEq t ci.type)
    IO.println s!"WHOLE_DEFEQ {ok}"
    return
  if mode.startsWith "keep" then
    let k := (mode.drop 4).toString
    lambdaBoundedTelescope ci.value! 5 fun xs e1 => do
      let ty ← inferType xs[4]!
      let _ ← runTC lps (do
        let _ ← Lean4Lean.TypeChecker.checkType ty
        modify fun (s : Lean4Lean.TypeChecker.State) =>
          { ngen := s.ngen
            inferTypeI := if k == "I" then s.inferTypeI else {}
            inferTypeC := if k == "C" then s.inferTypeC else {}
            whnfCoreCache := if k == "WC" then s.whnfCoreCache else {}
            whnfCache := if k == "W" then s.whnfCache else {}
            eqvManager := if k == "E" then s.eqvManager else {}
            failure := if k == "F" then s.failure else {}
            unfold := if k == "U" then s.unfold else {} }
        Lean4Lean.TypeChecker.checkType e1)
      IO.println s!"KEEP_OK {k}"
    return
  if mode == "warm" then
    lambdaBoundedTelescope ci.value! 5 fun xs e1 => do
      let ty ← inferType xs[4]!
      let _ ← runTC lps (do let _ ← Lean4Lean.TypeChecker.checkType ty; Lean4Lean.TypeChecker.checkType e1)
      IO.println "WARM_OK"
    return
  if mode == "reabs" then
    lambdaBoundedTelescope ci.value! 5 fun xs e1 => do
      let e' ← mkLambdaFVars #[xs[4]!] e1
      IO.println s!"reabs same={e' == ci.value!.getAppFn} lamHead={e'.isLambda}"; (← IO.getStdout).flush
      lambdaBoundedTelescope ci.value! 4 fun ys e4 => do
        let e4' := e'.replaceFVars (xs.extract 0 4) ys
        IO.println s!"structEq={e4' == e4}"; (← IO.getStdout).flush
      let _ ← runTC lps (Lean4Lean.TypeChecker.checkType e')
      IO.println "REABS_OK"
    return
  if mode.startsWith "strip" then
    let k := (mode.drop 5).toString.toNat!
    lambdaBoundedTelescope ci.value! k fun xs e1 => do
      IO.println s!"stripped {xs.size}"; (← IO.getStdout).flush
      let t ← runTC lps (Lean4Lean.TypeChecker.checkType e1)
      IO.println s!"STRIP_OK {k}"
    return
  if mode == "fromJ" || mode == "fromh" then
    lambdaTelescope ci.value! fun _ e1 => do
      if mode == "fromJ" then
        let t ← runTC lps (Lean4Lean.TypeChecker.checkType e1)
        IO.println s!"FROMJ_OK {t.getAppFn}"
      else
        let .letE n ty v b _ := e1 | throwError "not let {e1.ctorName}"
        withLetDecl n ty v fun fv => do
          let e2 := b.instantiate1 fv
          IO.println s!"e2 kind {e2.ctorName}"; (← IO.getStdout).flush
          let t ← runTC lps (Lean4Lean.TypeChecker.checkType e2)
          IO.println s!"FROMH_OK {t.getAppFn}"
    return
  lambdaLetTelescope ci.value! fun xs body => do
    let mut ps : Array (String × Expr) := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      ps := ps.push (s!"binder-type {d.userName}", d.type)
      if let some val := d.value? (allowNondep := true) then ps := ps.push (s!"let-value {d.userName}", val)
    ps := ps.push ("body-head", body.getAppFn)
    let a := body.getAppArgs
    for i in [:a.size] do ps := ps.push (s!"body-arg {i}", a[i]!)
    if mode.startsWith "letdefeq" then
      let which := (mode.drop 8).toString
      for x in xs do
        let d ← x.fvarId!.getDecl
        if let some val := d.value? (allowNondep := true) then
          if which == "" || which == d.userName.toString then
            let vt ← runTC lps (Lean4Lean.TypeChecker.inferType val)
            let ok ← runTC lps (Lean4Lean.TypeChecker.isDefEq vt d.type)
            IO.println s!"LETDEFEQ {d.userName} {ok}"
      return
    if mode == "body" then
      let t ← runTC lps (Lean4Lean.TypeChecker.checkType body)
      IO.println s!"BODY_OK typehead={t.getAppFn}"
      return
    if mode == "list" then
      for i in [:ps.size] do IO.println s!"{i}: {ps[i]!.1}"
    else
      let i := mode.toNat!
      let t ← runTC lps (Lean4Lean.TypeChecker.checkType ps[i]!.2)
      IO.println s!"PIECE_OK {i} {ps[i]!.1} typehead={t.getAppFn}"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{module := args[0]!.toName}] {} fun env => do
    let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0 }
    discard <| ((go args[1]!.toName args[2]!).run' {}).toIO ctx { env }

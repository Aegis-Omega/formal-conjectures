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

import AegisSixthV1
namespace NDeps
open Lean Elab Command

def isLocal (n : Name) : Bool :=
  (`New).isPrefixOf n || (`AegisOmega).isPrefixOf n

def isNField (n : Name) : Bool :=
  let s := n.toString
  (s.endsWith ".log_N_mem" || s.endsWith ".piN_mul_star" || s.endsWith ".N_prime" ||
   s.endsWith ".N_modEq_one" || s.endsWith ".N_modEq_one_q₂_sq" || s.endsWith ".β_mul_star" ||
   s.endsWith ".piN" ) && isLocal n

partial def ndClosure (env : Environment) (root : Name) : Std.HashMap Name Name := Id.run do
  let mut seen : Std.HashMap Name Name := {}
  let mut stack : Array Name := #[root]
  seen := seen.insert root root
  while !stack.isEmpty do
    let n := stack.back!; stack := stack.pop
    match env.find? n with
    | none => pure ()
    | some ci =>
      let cs := ci.type.getUsedConstants ++ (match ci with | .thmInfo v => v.value.getUsedConstants | .defnInfo v => v.value.getUsedConstants | .opaqueInfo v => v.value.getUsedConstants | _ => #[])
      for c in cs do
        if isLocal c && !seen.contains c then
          seen := seen.insert c n; stack := stack.push c
  return seen

def NDeps.report (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let m : Std.HashMap Name Name := NDeps.ndClosure env root
  let keys := [`New.Data.log_N_mem, `New.Data.log_N_mem_Icc, `New.Data.log_N_mem_Icc_logLevelTarget,
    `New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue,
    `New.Data.N_prime, `New.Data.N_modEq_one_q₂_sq, `New.Data.piN_mul_star, `New.Filling.piN_mul_star,
    `New.Data.f_div_N_sub_one_le]
  let mut lines : Array String := #[]
  for k in keys do
    if m.contains k then
      -- direct users of k inside the closure
      let users := m.toList.filterMap fun (c,_) =>
        match env.find? c with
        | some ci =>
          let cs := ci.type.getUsedConstants ++ (match ci with | .thmInfo v => v.value.getUsedConstants | .defnInfo v => v.value.getUsedConstants | _ => #[])
          if cs.contains k then some c else none
        | none => none
      lines := lines.push s!"  {k}: YES; direct users ({users.length}): {users.take 12}"
    else lines := lines.push s!"  {k}: no"
  logInfo m!"{root} ({m.size})\n{String.intercalate "\n" lines.toList}"

end NDeps
open NDeps in
elab "#ndeps " n:ident : command => NDeps.report n.getId

#ndeps New.Data.square_cover
#ndeps New.Data.square_span
#ndeps New.Data.indexLe_many_square
#ndeps New.Data.square_long
#ndeps AegisOmega.Discrete.Lift.sixth_balance
#ndeps New.Data.f_div_N_sub_one_le

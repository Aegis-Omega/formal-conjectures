import FormalConjecturesUtil.AegisQ20.AegisMeshV1

/-!
# Audit of the Landau end (run: `lake env lean research/rh/aegis_math/alpoge_map/landau_rows/Audit.lean`)

`closureOf env roots` is the set of constants reachable from `roots` through types and values
(theorem proofs included), without expanding library constants (Lean, Mathlib and their
dependencies cannot reach grh-lean). A constant counts as grh-lean (Alpöge et al.) when its module is
`New.*` or `Lib.*`, under either module naming (plain `New.*`, or the Q20 tree's
`FormalConjecturesUtil.AegisQ20.New.*`).
-/

open Lean Meta Elab Command

namespace AegisOmega.ClosureAudit

def grhModule (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[i.toNat]!
  let alp := [`New, `Lib, `FormalConjecturesUtil.AegisQ20.New, `FormalConjecturesUtil.AegisQ20.Lib]
  if alp.any (·.isPrefixOf m) then some m else none

/-- Library roots that cannot depend on grh-lean; the traversal does not expand their constants
(they are still recorded as reached). -/
def libraryRoots : List Name :=
  [`Init, `Lean, `Std, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
    `LeanSearchClient, `ImportGraph]

def isLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => libraryRoots.contains (env.header.moduleNames[i.toNat]!).getRoot
  | none => false

def closureOf (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := roots.toArray
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if isLibrary env n then continue
    if let some ci := env.find? n then
      let mut cs := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then cs := cs ++ v.getUsedConstants
      for c in cs do
        unless seen.contains c do stack := stack.push c
  return seen

def kind : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

/-- Print, for `roots`, the grh-lean constants reached, by kind, and the grh-lean theorems. -/
def report (roots : List Name) (listThms : Nat := 40) : CommandElabM Unit := do
  let env ← getEnv
  let cl := closureOf env roots
  let mut counts : Std.HashMap String Nat := {}
  let mut thms : Array Name := #[]
  let mut total : Nat := 0
  for n in cl do
    if (grhModule env n).isSome then
      if let some ci := env.find? n then
        total := total + 1
        counts := counts.insert (kind ci) (counts.getD (kind ci) 0 + 1)
        if kind ci == "thm" then thms := thms.push n
  let sorted := thms.qsort (·.toString < ·.toString)
  let byKind := counts.toList.map (fun (k, v) => s!"{k} {v}") |> String.intercalate ", "
  logInfo m!"{roots}: reached {cl.size} constants (library constants not expanded); grh-lean {total} ({byKind})"
  logInfo m!"grh-lean theorems ({sorted.size}, first {listThms}): {sorted.toList.take listThms}"

/-- For each pair, check that the two constants have defeq types and the same binder infos. -/
def comparePairs (pairs : List (Name × Name)) : CommandElabM Unit := liftTermElabM do
  for (a, b) in pairs do
    let ca ← getConstInfo a
    let cb ← getConstInfo b
    let binders (t : Expr) : MetaM (List BinderInfo) :=
      forallTelescope t fun xs _ => xs.toList.mapM fun x => return (← x.fvarId!.getDecl).binderInfo
    let ba ← binders ca.type
    let bb ← binders cb.type
    let dq ← isDefEq ca.type cb.type
    logInfo m!"{b}: defeq_type={dq} same_binders={ba == bb} syntactic={ca.type == cb.type}"

end AegisOmega.ClosureAudit

namespace AegisOmega.ClosureAudit

/-- grh-lean theorems reached from `roots` but not from `except`. -/
def reportDiff (roots except : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let a := closureOf env roots
  let b := closureOf env except
  let mut out : Array Name := #[]
  for n in a do
    if !b.contains n && (grhModule env n).isSome then
      if let some ci := env.find? n then
        if kind ci == "thm" then out := out.push n
  let sorted := out.qsort (·.toString < ·.toString)
  logInfo m!"grh-lean theorems reached from {roots} but not from {except}: {sorted.size}: {sorted.toList}"

/-- The grh-lean constants used directly (in a type or value) by declarations of `mods`:
the rows of `alpoge_map/interface.tsv` for these modules. -/
def directUses (mods : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut rows : NameSet := {}
  let mut names : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if mods.contains env.header.moduleNames[i]! then
      names := names ++ env.header.moduleData[i]!.constNames
  for n in names do
    let some ci := env.find? n | continue
    let mut cs := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then cs := cs ++ v.getUsedConstants
    for c in cs do
      if (grhModule env c).isSome then rows := rows.insert c
  let sorted := rows.toArray.qsort (·.toString < ·.toString)
  let tagged := sorted.toList.map fun c => s!"{kind (env.find? c).get!} {c}"
  logInfo m!"direct grh-lean uses by {mods}: {sorted.size}: {tagged}"

end AegisOmega.ClosureAudit

namespace AegisOmega.ClosureAudit

/-- The grh-lean frontier of `roots`: traverse types and values through non-library, non-grh-lean
constants only (the AEGIS part), and collect the grh-lean constants hit. Every grh-lean
declaration that `roots` reaches is reached through one of these. -/
def frontier (roots : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut hit : NameSet := {}
  let mut aegis : Nat := 0
  let mut stack : Array Name := roots.toArray
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if (grhModule env n).isSome then
      hit := hit.insert n
      continue
    if isLibrary env n then continue
    aegis := aegis + 1
    if let some ci := env.find? n then
      let mut cs := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then cs := cs ++ v.getUsedConstants
      for c in cs do
        unless seen.contains c do stack := stack.push c
  let sorted := hit.toArray.qsort (·.toString < ·.toString)
  let tagged := sorted.toList.map fun c => s!"{kind (env.find? c).get!} {c}"
  logInfo m!"{roots}: {aegis} non-library, non-grh-lean constants traversed; grh-lean frontier {sorted.size}: {tagged}"

end AegisOmega.ClosureAudit

open AegisOmega.ClosureAudit

run_cmd comparePairs [
  (`New.lambdaKResidueClass_nonneg, `AegisOmega.LandauRows.lambdaKResidueClass_nonneg),
  (`New.lambdaKResidueClass_le_two_mul_vonMangoldt,
    `AegisOmega.LandauRows.lambdaKResidueClass_le_two_mul_vonMangoldt),
  (`New.sum_vonMangoldt_div_le, `AegisOmega.LandauRows.sum_vonMangoldt_div_le),
  (`New.analyticAt_entireL, `AegisOmega.LandauRows.analyticAt_entireL),
  (`New.analyticOrderNatAt_entireL_eq_zero_iff,
    `AegisOmega.LandauRows.analyticOrderNatAt_entireL_eq_zero_iff),
  (`New.analyticAt_logDerivMean_of_one_le_re,
    `AegisOmega.LandauRows.analyticAt_logDerivMean_of_one_le_re),
  (`New.LSeries_lambdaKResidueClass_eq_add_logDerivMean,
    `AegisOmega.LandauRows.LSeries_lambdaKResidueClass_eq_add_logDerivMean),
  (`New.ofReal_re_logDerivMean_one, `AegisOmega.LandauRows.ofReal_re_logDerivMean_one),
  (`New.tendsto_sub_mul_logDerivMean, `AegisOmega.LandauRows.tendsto_sub_mul_logDerivMean)]

run_cmd report [`AegisOmega.LandauRows.lambdaKResidueClass_nonneg,
  `AegisOmega.LandauRows.lambdaKResidueClass_le_two_mul_vonMangoldt,
  `AegisOmega.LandauRows.sum_vonMangoldt_div_le, `AegisOmega.LandauRows.analyticAt_entireL,
  `AegisOmega.LandauRows.analyticOrderNatAt_entireL_eq_zero_iff,
  `AegisOmega.LandauRows.analyticAt_logDerivMean_of_one_le_re,
  `AegisOmega.LandauRows.LSeries_lambdaKResidueClass_eq_add_logDerivMean,
  `AegisOmega.LandauRows.ofReal_re_logDerivMean_one,
  `AegisOmega.LandauRows.tendsto_sub_mul_logDerivMean]

run_cmd frontier [`AegisOmega.Discrete.Lift.rh_of_samples]
run_cmd directUses [`FormalConjecturesUtil.AegisQ20.AegisDiscreteV1, `FormalConjecturesUtil.AegisQ20.AegisObstructionV1, `FormalConjecturesUtil.AegisQ20.AegisMeshV1]

run_cmd report [`New.lambdaKResidueClass_nonneg, `New.lambdaKResidueClass_le_two_mul_vonMangoldt,
  `New.sum_vonMangoldt_div_le, `New.analyticAt_entireL, `New.analyticOrderNatAt_entireL_eq_zero_iff,
  `New.analyticAt_logDerivMean_of_one_le_re, `New.LSeries_lambdaKResidueClass_eq_add_logDerivMean,
  `New.ofReal_re_logDerivMean_one, `New.tendsto_sub_mul_logDerivMean] 5

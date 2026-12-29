import FormalConjecturesUtil.AegisQ20.AegisPolyaVinogradovV1
import FormalConjecturesUtil.AegisQ20.AegisDirichletThetaV1
import FormalConjecturesUtil.AegisQ20.Lib.Analytic.QuadraticTwist

/-!
# Audit of TWIST-01 and TWIST-02 (run: `lake env lean research/rh/aegis_math/alpoge_map/twist/Audit.lean`)

The helpers come from `../landau_rows/Audit.lean`. `closureOf env roots` is the set of constants
reachable from `roots` through types and values (theorem proofs included), without expanding
library constants (Lean, Mathlib and their dependencies cannot reach grh-lean). A constant counts as
grh-lean (Alpöge et al.) when its module is `New.*` or `Lib.*`, under either module naming (plain
`New.*`, or the Q20 tree's `FormalConjecturesUtil.AegisQ20.New.*`).

The commands at the end check that the five statements of `AegisPolyaVinogradovV1` have the types
and binders of the five grh-lean lemmas (`comparePairs`), that their proofs reach no grh-lean
constant (`report`), and what is left of the cone of `New.exists_entireL_quadTwist_ne_zero` once
those five are cut (`coneByModule`). The output is `audit.log`.

TWIST-02 does the same for the 21 constants of `AegisDirichletThetaV1` (four definitions and 17
lemmas) against grh-lean's `DirichletTheta`. For the four definitions, `compareValues` also checks
that the bodies are defeq: a lemma about an AEGIS definition is then a lemma about the grh-lean one.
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

/-- `closureOf`, except that the constants in `stops` are neither recorded nor expanded: what is
left of the cone when they are proved outside grh-lean. -/
def closureStop (env : Environment) (roots stops : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : Array Name := roots.toArray
  while h : stack.size > 0 do
    let n := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains n || stops.contains n then continue
    seen := seen.insert n
    if isLibrary env n then continue
    if let some ci := env.find? n then
      let mut cs := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then cs := cs ++ v.getUsedConstants
      for c in cs do
        unless seen.contains c do stack := stack.push c
  return seen

/-- The grh-lean constants reachable from `roots`, by module: in full, and with `stops` cut. -/
def coneByModule (roots stops : List Name) : CommandElabM Unit := do
  let env ← getEnv
  for (label, cl) in [("full", closureOf env roots), ("stops cut", closureStop env roots stops)] do
    let mut counts : Std.HashMap String Nat := {}
    let mut total : Nat := 0
    for n in cl do
      if let some m := grhModule env n then
        total := total + 1
        counts := counts.insert m.getString! (counts.getD m.getString! 0 + 1)
    let rows := (counts.toList.map (fun (m, k) => s!"{m} {k}")).toArray.qsort (· < ·)
    logInfo m!"{label}: grh-lean {total}: {rows.toList}"

/-- For each pair of definitions, check that their bodies are defeq. -/
def compareValues (pairs : List (Name × Name)) : CommandElabM Unit := liftTermElabM do
  for (a, b) in pairs do
    let ca ← getConstInfo a
    let cb ← getConstInfo b
    match ca.value?, cb.value? with
    | some va, some vb =>
      let dq ← isDefEq va vb
      logInfo m!"{b} (body): defeq={dq} syntactic={va == vb}"
    | _, _ => logInfo m!"{b} (body): no value"

end AegisOmega.ClosureAudit

open AegisOmega.ClosureAudit

run_cmd comparePairs [
  (`AegisOmega.Twist.polya_vinogradov, `New.polya_vinogradov),
  (`AegisOmega.Twist.norm_sum_le_of_isPrimitive, `New.norm_sum_le_of_isPrimitive),
  (`AegisOmega.Twist.norm_gaussSum_of_isPrimitive, `New.norm_gaussSum_of_isPrimitive),
  (`AegisOmega.Twist.exists_isPrimitive_changeLevel_eq, `New.exists_isPrimitive_changeLevel_eq),
  (`AegisOmega.Twist.prod_euler_factor_ne_zero, `New.prod_euler_factor_ne_zero)]

-- The AEGIS proofs reach no grh-lean constant; the grh-lean ones reach their own cone.
run_cmd report [`AegisOmega.Twist.polya_vinogradov, `AegisOmega.Twist.norm_sum_le_of_isPrimitive,
  `AegisOmega.Twist.norm_gaussSum_of_isPrimitive, `AegisOmega.Twist.exists_isPrimitive_changeLevel_eq,
  `AegisOmega.Twist.prod_euler_factor_ne_zero] 5
run_cmd report [`New.polya_vinogradov, `New.norm_sum_le_of_isPrimitive,
  `New.norm_gaussSum_of_isPrimitive, `New.exists_isPrimitive_changeLevel_eq,
  `New.prod_euler_factor_ne_zero] 5

-- The cone of the lemma the Landau end uses, with the five grh-lean constants above cut.
def twistStops : List Name :=
  [`New.polya_vinogradov, `New.norm_sum_le_of_isPrimitive, `New.norm_gaussSum_of_isPrimitive,
    `New.exists_isPrimitive_changeLevel_eq, `New.prod_euler_factor_ne_zero]

run_cmd coneByModule [`New.exists_entireL_quadTwist_ne_zero] twistStops

/-! ## TWIST-02: `AegisDirichletThetaV1` against grh-lean's `DirichletTheta` -/

run_cmd compareValues [
  (`AegisOmega.Twist.gaussianMonomial, `New.gaussianMonomial),
  (`AegisOmega.Twist.gaussianTheta, `New.gaussianTheta),
  (`AegisOmega.Twist.thetaSeries, `New.thetaSeries),
  (`AegisOmega.Twist.gaussianMellin, `New.gaussianMellin)]

run_cmd comparePairs [
  (`AegisOmega.Twist.gaussianMonomial, `New.gaussianMonomial),
  (`AegisOmega.Twist.gaussianTheta, `New.gaussianTheta),
  (`AegisOmega.Twist.thetaSeries, `New.thetaSeries),
  (`AegisOmega.Twist.gaussianMellin, `New.gaussianMellin),
  (`AegisOmega.Twist.cpow_smul_thetaSeries, `New.cpow_smul_thetaSeries),
  (`AegisOmega.Twist.exists_pos_le_norm_gaussianMellin, `New.exists_pos_le_norm_gaussianMellin),
  (`AegisOmega.Twist.gaussianMellin_differentiableOn_and_bdd, `New.gaussianMellin_differentiableOn_and_bdd),
  (`AegisOmega.Twist.hasMellin_thetaSeries_char, `New.hasMellin_thetaSeries_char),
  (`AegisOmega.Twist.integrableOn_norm_thetaSeries_div, `New.integrableOn_norm_thetaSeries_div),
  (`AegisOmega.Twist.integral_norm_thetaSeries_div, `New.integral_norm_thetaSeries_div),
  (`AegisOmega.Twist.measurable_gaussianTheta, `New.measurable_gaussianTheta),
  (`AegisOmega.Twist.measurable_thetaSeries, `New.measurable_thetaSeries),
  (`AegisOmega.Twist.mellin_differentiableOn_and_bounded, `New.mellin_differentiableOn_and_bounded),
  (`AegisOmega.Twist.mellin_gaussianTheta_char, `New.mellin_gaussianTheta_char),
  (`AegisOmega.Twist.mellin_thetaSeries, `New.mellin_thetaSeries),
  (`AegisOmega.Twist.mellin_thetaSeries_moebius, `New.mellin_thetaSeries_moebius),
  (`AegisOmega.Twist.norm_gaussianMonomial_le, `New.norm_gaussianMonomial_le),
  (`AegisOmega.Twist.norm_gaussianTheta_char_le, `New.norm_gaussianTheta_char_le),
  (`AegisOmega.Twist.norm_mul_moebius_le_one, `New.norm_mul_moebius_le_one),
  (`AegisOmega.Twist.norm_thetaSeries_le, `New.norm_thetaSeries_le),
  (`AegisOmega.Twist.summable_and_norm_gaussianTheta_le, `New.summable_and_norm_gaussianTheta_le)]

-- The AEGIS proofs reach no grh-lean constant; the grh-lean ones reach their own cone.
run_cmd report [`AegisOmega.Twist.gaussianMonomial, `AegisOmega.Twist.gaussianTheta, `AegisOmega.Twist.thetaSeries, `AegisOmega.Twist.gaussianMellin, `AegisOmega.Twist.cpow_smul_thetaSeries, `AegisOmega.Twist.exists_pos_le_norm_gaussianMellin, `AegisOmega.Twist.gaussianMellin_differentiableOn_and_bdd, `AegisOmega.Twist.hasMellin_thetaSeries_char, `AegisOmega.Twist.integrableOn_norm_thetaSeries_div, `AegisOmega.Twist.integral_norm_thetaSeries_div, `AegisOmega.Twist.measurable_gaussianTheta, `AegisOmega.Twist.measurable_thetaSeries, `AegisOmega.Twist.mellin_differentiableOn_and_bounded, `AegisOmega.Twist.mellin_gaussianTheta_char, `AegisOmega.Twist.mellin_thetaSeries, `AegisOmega.Twist.mellin_thetaSeries_moebius, `AegisOmega.Twist.norm_gaussianMonomial_le, `AegisOmega.Twist.norm_gaussianTheta_char_le, `AegisOmega.Twist.norm_mul_moebius_le_one, `AegisOmega.Twist.norm_thetaSeries_le, `AegisOmega.Twist.summable_and_norm_gaussianTheta_le] 5
run_cmd report [`New.gaussianMonomial, `New.gaussianTheta, `New.thetaSeries, `New.gaussianMellin, `New.cpow_smul_thetaSeries, `New.exists_pos_le_norm_gaussianMellin, `New.gaussianMellin_differentiableOn_and_bdd, `New.hasMellin_thetaSeries_char, `New.integrableOn_norm_thetaSeries_div, `New.integral_norm_thetaSeries_div, `New.measurable_gaussianTheta, `New.measurable_thetaSeries, `New.mellin_differentiableOn_and_bounded, `New.mellin_gaussianTheta_char, `New.mellin_thetaSeries, `New.mellin_thetaSeries_moebius, `New.norm_gaussianMonomial_le, `New.norm_gaussianTheta_char_le, `New.norm_mul_moebius_le_one, `New.norm_thetaSeries_le, `New.summable_and_norm_gaussianTheta_le] 5

-- The cone of the Landau end's lemma with the TWIST-01 and TWIST-02 constants cut.
def thetaStops : List Name :=
  [`New.gaussianMonomial, `New.gaussianTheta, `New.thetaSeries, `New.gaussianMellin, `New.cpow_smul_thetaSeries, `New.exists_pos_le_norm_gaussianMellin, `New.gaussianMellin_differentiableOn_and_bdd, `New.hasMellin_thetaSeries_char, `New.integrableOn_norm_thetaSeries_div, `New.integral_norm_thetaSeries_div, `New.measurable_gaussianTheta, `New.measurable_thetaSeries, `New.mellin_differentiableOn_and_bounded, `New.mellin_gaussianTheta_char, `New.mellin_thetaSeries, `New.mellin_thetaSeries_moebius, `New.norm_gaussianMonomial_le, `New.norm_gaussianTheta_char_le, `New.norm_mul_moebius_le_one, `New.norm_thetaSeries_le, `New.summable_and_norm_gaussianTheta_le]

run_cmd coneByModule [`New.exists_entireL_quadTwist_ne_zero] (twistStops ++ thetaStops)

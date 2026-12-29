import FormalConjecturesUtil.AegisQ20.AegisMeshV1
import AegisTwistSelectV1

/-!
# Cone check for TWIST-03..05

`rh_of_sampleInput : SampleInput → RiemannHypothesis` (ZL definitions, `TwistSelection` proved by
`twistSelection`). The report lists the modules of the constants in the dependency cone (types and
values). The Q20 `AegisOmega.Discrete.Lift.rh_of_samples` is the control: it reaches the Alpöge
modules.
-/

open Lean

def coneModules (root : Name) : CoreM (Array (Name × Nat)) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut counts : NameMap Nat := {}
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    let mod := match env.getModuleIdxFor? c with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `this_file
    counts := counts.insert mod (counts.getD mod 0 + 1)
    for d in ci.type.getUsedConstants do stack := stack.push d
    if let some v := ci.value? (allowOpaque := true) then
      for d in v.getUsedConstants do stack := stack.push d
  return counts.toList.toArray

def classify (m : Name) : String :=
  let s := m.toString
  if s == "FormalConjecturesUtil.AegisQ20.AegisPolyaVinogradovV1" ||
      s == "FormalConjecturesUtil.AegisQ20.AegisDirichletThetaV1" then "AEGIS TWIST-01/02 (#92)"
  else if s.startsWith "FormalConjecturesUtil.AegisQ20.Aegis" then "AEGIS Q20"
  else if s.startsWith "FormalConjecturesUtil" then "Alpoge (FormalConjecturesUtil, non-Aegis)"
  else if s.startsWith "AegisTwist" then "AEGIS TWIST-03..05"
  else if s.startsWith "AegisLandauZLShimV1" || s.endsWith "ZLV1" then "AEGIS Q18 (shim, copies)"
  else if s.startsWith "Aegis" || s.startsWith "ZetaRealNeg" then "AEGIS ZL lane"
  else if s.startsWith "Mathlib" then "Mathlib"
  else if s == "this_file" then "this file"
  else "Lean core / Batteries / other"

def report (root : Name) : CoreM Unit := do
  let cs ← coneModules root
  let mut cat : Std.HashMap String Nat := {}
  let mut total := 0
  for (m, n) in cs do
    cat := cat.insert (classify m) (cat.getD (classify m) 0 + n)
    total := total + n
  IO.println s!"{root}: {total} constants"
  for (k, v) in cat.toList do IO.println s!"  {k}: {v}"
  let alp := cs.filter fun (m, _) => classify m == "Alpoge (FormalConjecturesUtil, non-Aegis)"
  IO.println s!"  Alpoge modules in the cone: {alp.size}"
  for (m, n) in alp do IO.println s!"    {m}: {n}"

#eval report `AegisOmega.DiscreteZL.Lift.rh_of_sampleInput
#eval report `AegisOmega.DiscreteZL.Lift.twistSelection
#eval report `AegisOmega.Discrete.Lift.rh_of_samples
#print axioms AegisOmega.DiscreteZL.Lift.twistSelection
#print axioms AegisOmega.DiscreteZL.Lift.rh_of_sampleInput

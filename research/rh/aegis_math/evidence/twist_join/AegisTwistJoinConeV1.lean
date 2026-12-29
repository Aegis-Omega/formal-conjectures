import FormalConjecturesUtil.AegisQ20.AegisMeshV1
import AegisTwistJoinV1

/-!
# Cone check for the two twist selections

`twistSelection` (Q19) and `joint_selection` (Mean–Bagua package) in one environment, with the
join theorems of `AegisTwistJoinV1`. The report lists the modules of the constants in each
dependency cone (types and values) and the constants the two selections share. The Q20
`AegisOmega.Discrete.Lift.rh_of_samples` is the control: it reaches the Alpöge modules.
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
  else if s == "AegisClassConvolutionV1" || s == "AegisClassMertensV1" || s == "AegisClassProgressionV1" || s == "AegisClassSupplyV1" || s == "AegisClassTailV1" || s == "AegisDyadicCRTV1" || s == "AegisDyadicGramV1" || s == "AegisDyadicPeriodsV1" || s == "AegisDyadicPoolV1" || s == "AegisDyadicPureV1" || s == "AegisDyadicTwistV1" || s == "AegisPure9239V1" || s == "AegisPureBoxV1" || s == "AegisPureJointV1" || s == "AegisPureStrideV1" || s == "AegisPureWeightedV1" || s == "AegisTwistDensityV1" || s == "AegisTwistMeanV1" || s == "AegisTwistPairsV1" || s == "AegisTwistStripV1" then "AEGIS Mean-Bagua twist (package)"
  else if s == "AegisTwistJoinV1" then "AEGIS twist join"
  else if s == "AegisTwistDetectV1" || s == "AegisTwistJacobiMeanV1" || s == "AegisTwistSelectV1" then
    "AEGIS TWIST-03..05 (Q19)"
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

def coneSet (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[root]
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    for d in ci.type.getUsedConstants do stack := stack.push d
    if let some v := ci.value? (allowOpaque := true) then
      for d in v.getUsedConstants do stack := stack.push d
  return seen

def shared (a b : Name) : CoreM Unit := do
  let env ← getEnv
  let sa ← coneSet a
  let sb ← coneSet b
  let mut cat : Std.HashMap String Nat := {}
  let mut n := 0
  for c in sa.toList do
    if sb.contains c then
      n := n + 1
      let mod := match env.getModuleIdxFor? c with
        | some idx => env.header.moduleNames[idx.toNat]!
        | none => `this_file
      cat := cat.insert (classify mod) (cat.getD (classify mod) 0 + 1)
  IO.println s!"shared by {a} and {b}: {n} constants"
  for (k, v) in cat.toList do IO.println s!"  {k}: {v}"

#eval report `AegisOmega.DiscreteZL.Lift.twistSelection
#eval report `AegisOmega.KernelMean.Packet.Dyadic.joint_selection
#eval shared `AegisOmega.DiscreteZL.Lift.twistSelection `AegisOmega.KernelMean.Packet.Dyadic.joint_selection
#eval report `AegisOmega.DiscreteZL.Lift.twistSelection_eq_joint
#eval report `AegisOmega.DiscreteZL.Lift.rh_of_sampleInput_joint
#eval report `AegisOmega.Discrete.Lift.rh_of_samples
#print axioms AegisOmega.DiscreteZL.Lift.twistSelection
#print axioms AegisOmega.KernelMean.Packet.Dyadic.joint_selection
#print axioms AegisOmega.DiscreteZL.Lift.twistSelection_eq_joint
#print axioms AegisOmega.DiscreteZL.Lift.rh_of_sampleInput_joint

import AegisPairedSamplesV1
open Lean Elab Command

def apClosure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.type.getUsedConstants do stack := stack.push m
      if let some v := ci.value? (allowOpaque := true) then
        for m in v.getUsedConstants do stack := stack.push m
      match ci with
      | .inductInfo i => for c in i.ctors do stack := stack.push c
      | .ctorInfo c => stack := stack.push c.induct
      | .recInfo r => for c in r.all do stack := stack.push c
      | _ => pure ()
  return seen

def apReport (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let s := apClosure env root
  let mut lib : Nat := 0
  let mut new : Nat := 0
  let mut aegis : Nat := 0
  let mut aegisMods : NameSet := {}
  for n in s.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      let ms := m.toString
      if ms.startsWith "FormalConjecturesUtil.AegisQ20.Lib." then lib := lib + 1
      else if ms.startsWith "FormalConjecturesUtil.AegisQ20.New." then new := new + 1
      else if ms.startsWith "FormalConjecturesUtil" || ms.startsWith "Aegis" then
        aegis := aegis + 1
        aegisMods := aegisMods.insert m
  logInfo m!"CLOSURE {root}: constants={s.size} Lib={lib} New={new} AEGIS={aegis} AEGIS modules={aegisMods.size}"
  let keys := ["rank_charge", "fee_scaled", "fee_places", "signed_cost", "cap_all", "pick_images",
    "two_log_square_cover", "square_span", "indexLe_many_square", "mul_rank_lt_two_pow", "exists_entireL_quadTwist_ne_zero", "fibre_integer", "rh_of_samples", "zero_exclusion", "no_zero_of_cap"]
  for k in keys do
    let hits := s.toList.filter fun n => match n with
      | .str _ last => last == k
      | _ => false
    logInfo m!"  {k}: {hits}"
  let fee := aegisMods.toList.filter fun m => (m.toString.splitOn "FibreFee").length > 1
  logInfo m!"  FibreFee modules reached: {fee}"


run_cmd apReport `AegisOmega.Paired.paired_riemannHypothesis
#print axioms AegisOmega.Paired.paired_riemannHypothesis
run_cmd do
  let env ← Lean.getEnv
  let s := apClosure env `AegisOmega.Paired.paired_riemannHypothesis
  let hits := s.toList.filter fun n => (n.toString.splitOn "quadTwist_ne_zero").length > 1 || (n.toString.splitOn "rank").length > 1
  Lean.logInfo m!"names containing quadTwist_ne_zero or rank: {hits.take 40}"

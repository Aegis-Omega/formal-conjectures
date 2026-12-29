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

def apGroups (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let s := apClosure env root
  let mut groups : Std.HashMap String Nat := {}
  for n in s.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := (env.header.moduleNames[i.toNat]!).toString
      let key :=
        if m.startsWith "FormalConjecturesUtil.AegisQ20.New." || m.startsWith "FormalConjecturesUtil.AegisQ20.Lib." then
          let parts := (m.drop "FormalConjecturesUtil.AegisQ20.".length).toString.splitOn "."
          String.intercalate "." (parts.take 2)
        else if m.startsWith "Mathlib" then "Mathlib"
        else if m.startsWith "FormalConjecturesUtil" || m.startsWith "Aegis" then "AEGIS"
        else (m.splitOn ".").head!
      groups := groups.insert key (groups.getD key 0 + 1)
  let arr := groups.toArray.qsort (fun a b => a.2 > b.2)
  logInfo m!"GROUPS {root}: {arr.toList}"

run_cmd apGroups `AegisOmega.Paired.arithmetic_samples

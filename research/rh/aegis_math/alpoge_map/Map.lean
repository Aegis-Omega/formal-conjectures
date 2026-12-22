import FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1
open Lean

def isOwn (m : Name) : Bool :=
  m.getPrefix == `FormalConjecturesUtil.AegisQ20 && (m.getString!.startsWith "Aegis")
def isGrh (m : Name) : Bool :=
  (`FormalConjecturesUtil.AegisQ20).isPrefixOf m && !isOwn m

#eval show CoreM Unit from do
  let env ← getEnv
  let modOf (c : Name) : Name :=
    match env.getModuleIdxFor? c with
    | some i => env.allImportedModuleNames[i.toNat]!
    | none => `none
  let used (c : Name) : Array Name :=
    match env.find? c with
    | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
    | some ci => ci.type.getUsedConstants
    | none => #[]
  let mut seen : Std.HashSet Name := {}
  let mut st : Array Name := #[``AegisOmega.fixed_riemannHypothesis]
  let mut iface : Std.HashMap Name (Array Name) := {}
  let mut grhReached : Std.HashSet Name := {}
  while !st.isEmpty do
    let c := st.back!; st := st.pop
    if seen.contains c then continue
    seen := seen.insert c
    let m := modOf c
    if !(`FormalConjecturesUtil).isPrefixOf m then continue
    if isGrh m then grhReached := grhReached.insert c
    for d in used c do
      if isOwn m && isGrh (modOf d) then
        iface := iface.insert d ((iface.getD d #[]).push c)
      if !seen.contains d then st := st.push d
  let mut grhMods : Std.HashSet Name := {}
  for c in grhReached do grhMods := grhMods.insert (modOf c)
  IO.println s!"GRH_DECLS_REACHED {grhReached.size} GRH_MODULES_REACHED {grhMods.size} IFACE {iface.size}"
  for (d, users) in iface.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    let ci := env.find? d
    let kind := match ci with
      | some (.thmInfo _) => "thm" | some (.defnInfo _) => "def" | some (.inductInfo _) => "ind"
      | some (.ctorInfo _) => "ctor" | some (.recInfo _) => "rec" | some (.axiomInfo _) => "AXIOM"
      | _ => "other"
    let us := (users.toList.eraseDups.map (fun u => (modOf u).getString!)).eraseDups
    IO.println s!"IF\t{kind}\t{d}\t{modOf d}\t{us}"

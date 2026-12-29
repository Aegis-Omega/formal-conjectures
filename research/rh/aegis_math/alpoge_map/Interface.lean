import FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1
open Lean

/-!
Recomputes `interface.tsv` for `AegisOmega.fixed_riemannHypothesis`. It uses the classification and
the `used` function of `Map.lean`, so it lists the same rows. Unlike `Map.lean`, it does not expand
constants of the grh-lean modules (`FormalConjecturesUtil.AegisQ20.New.*`, `.Lib.*`): they cannot
lead back to AEGIS constants, so the set of AEGIS constants reached is the same. Output: the TSV
on stdout, without compiler-generated auxiliaries (`._proof_n`, `._simp_n`, `.congr_simp`, `.eq_n`,
`.eq_def`, `.match_n`). `README.md` does not list `._simp_n`, but the 2026-12-22 table has none.
Run: `lake env lean research/rh/aegis_math/alpoge_map/Interface.lean | tail -n +2 > interface.tsv`
(the first line is `ALL_DIRECT n NAMED m`).
-/

def isOwn (m : Name) : Bool :=
  m.getPrefix == `FormalConjecturesUtil.AegisQ20 && (m.getString!.startsWith "Aegis")
def isGrh (m : Name) : Bool :=
  (`FormalConjecturesUtil.AegisQ20).isPrefixOf m && !isOwn m
def isGrhLean (m : Name) : Bool :=
  (`FormalConjecturesUtil.AegisQ20.New).isPrefixOf m || (`FormalConjecturesUtil.AegisQ20.Lib).isPrefixOf m
def isAux (d : Name) : Bool :=
  match d with
  | .str _ s =>
    let num (p : String) := s.startsWith p && (s.drop p.length).all Char.isDigit && s.length > p.length
    num "_proof_" || num "_simp_" || num "eq_" || num "match_" || s == "congr_simp" || s == "eq_def"
  | _ => false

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
  while !st.isEmpty do
    let c := st.back!; st := st.pop
    if seen.contains c then continue
    seen := seen.insert c
    let m := modOf c
    if !(`FormalConjecturesUtil).isPrefixOf m then continue
    if isGrhLean m then continue
    for d in used c do
      if isOwn m && isGrh (modOf d) then
        iface := iface.insert d ((iface.getD d #[]).push c)
      if !seen.contains d then st := st.push d
  IO.println s!"ALL_DIRECT {iface.size} NAMED {(iface.toArray.filter (fun p => !isAux p.1)).size}"
  IO.println "kind\tdeclaration\tmodule\tused_by"
  for (d, users) in iface.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    if isAux d then continue
    let kind := match env.find? d with
      | some (.thmInfo _) => "thm" | some (.defnInfo _) => "def" | some (.inductInfo _) => "ind"
      | some (.ctorInfo _) => "ctor" | some (.recInfo _) => "rec" | some (.axiomInfo _) => "AXIOM"
      | _ => "other"
    let us := (users.toList.eraseDups.map (fun u => (modOf u).getString!)).eraseDups
    IO.println s!"{kind}\t{d}\t{modOf d}\t{us}"

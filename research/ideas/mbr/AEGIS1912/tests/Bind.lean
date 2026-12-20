import Lean.Replay
import Lean.Util.FoldConsts

/-!
Compare an index of self-contained proof fragments against a separate import of only the
pinned Mathlib. No AEGIS or external proof object is on that search path.
No proof imports this tool. This is an identity check, not a kernel.
-/
open Lean

private def deps (c : ConstantInfo) : List Name :=
  let extra := match c with
    | .inductInfo i => i.all
    | .ctorInfo k => [k.induct]
    | .recInfo r => r.rules.flatMap (fun u => u.rhs.getUsedConstantsAsSet.toList)
    | .quotInfo _ => [`Eq]
    | _ => []
  extra ++ c.getUsedConstantsAsSet.toList

private partial def collect (env : Environment) (queue : List Name)
    (seen : Std.HashMap Name ConstantInfo) : IO (Std.HashMap Name ConstantInfo) := do
  match queue with
  | [] => return seen
  | n :: ns =>
    if seen.contains n then return ← collect env ns seen
    let some ci := env.constants.map₁[n]? | throw <| IO.userError s!"missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unreplayed {n}"
    return ← collect env (deps ci ++ ns) (seen.insert n ci)

private def owner (env : Environment) (n : Name) : IO Name := do
  let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"unknown owner {n}"
  return env.header.moduleNames[i.toNat]!

private def same (x y : ConstantInfo) : Bool :=
  x.name == y.name && x.levelParams == y.levelParams && x.type.equal y.type &&
    match x,y with
    | .axiomInfo a,.axiomInfo b => a == b
    | .defnInfo a,.defnInfo b => a == b && a.value.equal b.value
    | .thmInfo a,.thmInfo b => a == b && a.value.equal b.value
    | .opaqueInfo a,.opaqueInfo b => a == b && a.value.equal b.value
    | .inductInfo a,.inductInfo b =>
      a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
      a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
    | .ctorInfo a,.ctorInfo b => a == b
    | .recInfo a,.recInfo b =>
      a == b && (a.rules.zip b.rules).all (fun (c,d) => c.rhs.equal d.rhs)
    | .quotInfo a,.quotInfo b => a.kind.ctorIdx == b.kind.ctorIdx
    | _,_ => false


private def bind (env : Environment) (path : System.FilePath) : IO Unit := do
  let (idx, _) ← readModuleData path
  let pieces : Array Import := (Array.range 32).map fun i => { module := s!"AegisRHPiece{i}".toName }
  unless !idx.isModule && idx.imports == pieces && idx.entries.isEmpty && idx.extraConstNames.isEmpty &&
      idx.constNames.isEmpty && idx.constants.isEmpty do
    throw <| IO.userError "wrong index"
  let mut all : Array ConstantInfo := #[]
  for p in pieces do
    let name := path.withFileName (p.module.toString ++ ".olean")
    let (data, _) ← readModuleData name
    unless !data.isModule && data.imports.isEmpty && data.entries.isEmpty &&
        data.extraConstNames.isEmpty && data.constNames == data.constants.map (·.name) do
      throw <| IO.userError "not a constant-only fragment"
    all := all ++ data.constants
  if (env.header.moduleNames.any fun m =>
      [`Lib, `New, `OAI, `Main].any (·.isPrefixOf m) || m.toString.startsWith "Aegis") then
    throw <| IO.userError "check the Mathlib-only reference"
  if env.contains `AegisOmega.riemannHypothesis then
    throw <| IO.userError "pre-existing conclusion in reference"
  unless (← owner env `RiemannHypothesis) == `Mathlib.NumberTheory.LSeries.RiemannZeta do
    throw <| IO.userError "reference owner"
  let reference ← collect env [`RiemannHypothesis] {}
  let mut seen : Std.HashSet Name := {}
  let mut common : Nat := 0
  for d in all do
    if seen.contains d.name then throw <| IO.userError s!"duplicate entry {d.name}"
    seen := seen.insert d.name
    if let some base := env.constants.map₁[d.name]? then
      unless same base d do throw <| IO.userError s!"different reference constant {d.name}"
      common := common + 1
  for n in reference.keys do
    unless seen.contains n do throw <| IO.userError s!"missing target dependency {n}"
  let some (.thmInfo t) := all.find? (·.name == `AegisOmega.riemannHypothesis)
    | throw <| IO.userError "terminal theorem missing"
  unless t.levelParams.isEmpty && t.type.equal (mkConst `RiemannHypothesis) do
    throw <| IO.userError "not bare RiemannHypothesis"
  IO.println s!"REFERENCE _root_.RiemannHypothesis owner=Mathlib.NumberTheory.LSeries.RiemannZeta"
  IO.println s!"TARGET_DEFINITION_CLOSURE {reference.size} missing=0"
  IO.println s!"SHARED_CONSTANTS {common} mismatches=0"
  IO.println s!"SLICE {all.size} unique_names={seen.size} terminal_type_exact=true"

unsafe def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "give a path to the closure"
  initSearchPath (← findSysroot)
  withImportModules #[{module := `Mathlib}] {} fun env => bind env path

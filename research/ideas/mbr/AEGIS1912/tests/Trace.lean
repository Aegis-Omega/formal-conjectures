import Lean.Replay
import Lean.Util.FoldConsts

/-!
Separate verifier, never imported by the proof. Based on the traversal in
AEGIS ASTRA 13 FreshSieve.lean. Record declaration owners and the arithmetic
interface, reject nonstandard axioms, compare serialized declarations with
the originals, then permit leanchecker to replay the zero-import slice.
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

private def kind (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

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

private def expose (out : String) (mod : Name) (cis : Array ConstantInfo) : IO Unit := do
  let data : ModuleData := {
    isModule := false, imports := #[], constNames := cis.map (·.name),
    constants := cis, extraConstNames := #[], entries := #[] }
  saveModuleData (out ++ ".olean") mod data
  let (d,_) ← readModuleData (out ++ ".olean")
  unless d.imports.isEmpty && d.entries.isEmpty && d.extraConstNames.isEmpty &&
      d.constants.size == cis.size && d.constNames == data.constNames do
    throw <| IO.userError "serialization header mismatch"
  for a in cis, b in d.constants do
    unless same a b do throw <| IO.userError s!"value changed: {a.name}"
  IO.println s!"RELOAD declarations={cis.size} imports={d.imports.size} mismatches=0"

private def allowed (n : Name) : Bool :=
  [`propext, `Classical.choice, `Quot.sound].contains n

private def bannedModules : List Name :=
  [`OAI,`Main,`Statements,`Challenge,`New.Reduction.MainInequality,
    `New.Reduction.OneSidedBound,`New.Reduction.Zeros.OneSidedBound,
    `New.Reduction.Zeros.Criterion,`New.Reduction.Criterion,`Lib.Analytic.Landau,
    `AegisAlpogeBridgeV1,`FormalConjectures]

private def isLocal (m : Name) : Bool := m.toString.startsWith "Aegis"

private def audit (env : Environment) (m n : Name) (out : String) (exactRH : Bool) : IO Unit := do
  let some (.thmInfo root) := env.constants.map₁[n]? | throw <| IO.userError "not a theorem"
  unless (← owner env n) == m do throw <| IO.userError s!"wrong owner for {n}"
  unless (← owner env `RiemannHypothesis) == `Mathlib.NumberTheory.LSeries.RiemannZeta do
    throw <| IO.userError "wrong owner for RiemannHypothesis"
  IO.println s!"ROOT {n} OWNER {m}"
  if exactRH then
    unless root.levelParams.isEmpty && root.type.equal (mkConst `RiemannHypothesis) do
      throw <| IO.userError "TYPE_REJECTED: expected bare Mathlib RiemannHypothesis"
    IO.println "EXACT_TYPE _root_.RiemannHypothesis OWNER Mathlib.NumberTheory.LSeries.RiemannZeta"
  for mod in env.header.moduleNames do
    if bannedModules.any (fun b => b.isPrefixOf mod) then
      throw <| IO.userError s!"disallowed imported module {mod}"
  let constants ← collect env [n] {}
  let cis := (constants.toList.map Prod.snd).toArray.qsort (fun x y => x.name.quickCmp y.name == .lt)
  IO.println s!"CLOSURE {cis.size}"
  if exactRH || m == `AegisDenseComparisonV1 then
    for input in [`New.Data.enough_forms, `New.Data.span_short_integralRamified_eq_top,
                  `New.Data.indexLe_normalizedPoincare, `New.Data.integral_forms_long] do
      unless constants.contains input do throw <| IO.userError s!"not reached: {input}"
      IO.println s!"GEOMETRY {input} OWNER {← owner env input}"
  if m == `AegisDenseComparisonV1 then
    if env.contains `AegisOmega.riemannHypothesis || constants.contains `RiemannHypothesis then
      throw <| IO.userError "RH is in the additional proof"
    IO.println "STRIP_CHECK local_rh_theorem_absent=true rh_definition_not_reached=true"
  (← IO.getStdout).flush
  let all ← IO.FS.Handle.mk (out ++ ".owners.tsv") .write
  let edge ← IO.FS.Handle.mk (out ++ ".edges.tsv") .write
  let imports ← IO.FS.Handle.mk (out ++ ".imports.txt") .write
  for mod in env.header.moduleNames do imports.putStrLn s!"{mod}"
  let mut ax : List Name := []
  for c in cis do
    let src ← owner env c.name
    all.putStrLn s!"{src}\t{kind c}\t{c.name}"
    if c matches .axiomInfo _ then
      unless allowed c.name do throw <| IO.userError s!"unapproved axiom {c.name}"
      ax := c.name :: ax
    if [`OAI,`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat,`Lean.trustCompiler].any
        (fun x => x.isPrefixOf c.name) then
      throw <| IO.userError s!"forbidden dependency {c.name}"
    if c.type.getUsedConstantsAsSet.contains `RiemannHypothesis then
      IO.println s!"RH_IN_TYPE {src} {c.name}"
      unless isLocal src do throw <| IO.userError s!"foreign RH dependency {c.name}"
    if isLocal src then
      for k in deps c do
        let dst ← owner env k
        edge.putStrLn s!"{src}\t{c.name}\t{dst}\t{k}"
  all.flush
  edge.flush
  imports.flush
  IO.println s!"AXIOMS {ax}"
  IO.println s!"IMPORTED_MODULES {env.header.moduleNames.size}"
  (← IO.getStdout).flush
  if m != `AegisDenseComparisonV1 then expose out out.toName cis

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (m,n,out,exactRH) ← match args with
    | ["terminal"] => pure (`AegisRiemannV1,`AegisOmega.riemannHypothesis,"AegisRHClosure",true)
    | ["characters"] => pure (`AegisDenseComparisonV1,`AegisOmega.dirichlet_strip,"CharacterAudit",false)
    | ["negative"] => pure (`AegisPriceV1,`AegisOmega.Discrete.Lift.rh_of_sparse,"Reject",true)
    | ["sample"] => pure (`AegisFrameV1,`AegisOmega.Discrete.Lift.frame_cost,"FrameClosure",false)
    | _ => throw <| IO.userError "expected terminal, characters, negative or sample"
  withImportModules #[{module := m}] {} fun env => audit env m n out exactRH

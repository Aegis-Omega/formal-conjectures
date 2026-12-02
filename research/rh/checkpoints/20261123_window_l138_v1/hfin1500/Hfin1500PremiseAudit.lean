import Hfin1500SampleBindings
import CvSSharpMomentWindowV1
import Lean

open Lean Meta Elab Command

run_cmd liftTermElabM do
  let target := `AEGIS.CvSSharpMomentWindowV1.window_of_certificate_gram2_moment
  let info ← getConstInfo target
  forallTelescope info.type fun args _ => do
    let find (name : Name) : MetaM Expr := do
      for arg in args do
        if (← arg.fvarId!.getDecl).userName == name then return arg
      throwError "Missing binder {name}"
    let hfin ← find `hfin
    let hlow ← find `hlow
    let lt ← Elab.Term.elabTerm (← `((13 / 8 : ℝ))) none
    let np := mkNatLit 1500
    let original := (← inferType hfin).replaceFVars #[← find `LT, ← find `NP] #[lt, np]
    let low := (← inferType hlow).replaceFVars #[← find `LT, ← find `NP] #[lt, np]
    let replay := mkAppN (mkConst `AEGIS.Hfin1500Binding.Hfin)
      #[← find `p, ← find `M, ← find `ι, ← find `Tτ, ← find `ε, ← find `lam, ← find `Brow]
    unless ← isDefEq original replay do
      throwError "hfin differs from extracted premise: {original}"
    if ← isDefEq low replay then
      throwError "hlow unexpectedly matches hfin"
    logInfo m!"hfin at LT=13/8 NP=1500: {original}"
    logInfo m!"hlow on the same Brow: {low}"

import FormalConjecturesUtil.AegisQ20.AegisMeshV1
import AegisMeshZLV1

/-!
# The Landau end over the ZL definitions, against the Q20 tree

`AegisMeshZLV1.rh_of_samples : TwistSelection → SampleInput → RiemannHypothesis` is the Q20 Landau
end rebuilt from Mathlib, the ZL lane and `AegisLandauZLShimV1`; it imports no Alpöge module. This
file imports it next to the Q20 `AegisMeshV1` and checks:

* the ZL definitions are the Q20 (Alpöge) ones, by `rfl`;
* `sampleInput_iff`: the two `SampleInput`s are one proposition (`Iff.rfl`);
* `twistSelection_of_alpoge`: `TwistSelection` from `exists_entireL_quadTwist_ne_zero`;
* `rh_of_samples_via_ZL`: the Q20 `SampleInput` gives RH through the ZL Landau end;
* `report`: the modules of the constants in a dependency cone. The ZL `rh_of_samples` reaches no
  constant of an Alpöge module; the Q20 one reaches 191 (the control).
-/

open Lean

namespace AegisOmega.LandauZLBridge

open AegisOmega.Discrete AegisOmega.Discrete.Lift

/-! The ZL definitions are the Q20 (Alpöge) ones, by `rfl`. -/
example (d : ℕ) [Fact d.Prime] : AegisOmega.GqAnalytic.chiK d = New.chiK d := rfl
example {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    AegisOmega.GqAnalytic.entL χ = New.entireL χ := rfl
example (d : ℕ) [Fact d.Prime] {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    AegisOmega.GqAnalytic.quadTwist ψ d = New.quadTwist ψ d := rfl
example (d q : ℕ) [Fact d.Prime] [NeZero q] :
    AegisOmega.GqAnalytic.Gq d q = New.logDerivMean d q := rfl
example (d q : ℕ) [Fact d.Prime] :
    AegisOmega.GqAnalytic.lamK d q = New.lambdaKResidueClass d q := rfl
example (d q : ℕ) [Fact d.Prime] (r : ℕ) :
    AegisOmega.GqAnalytic.lamSum d q r = New.lambdaKSum d q r := rfl
example (d q : ℕ) [Fact d.Prime] [NeZero q] :
    AegisOmega.GqAnalytic.primeRem d q = New.primeRemainder d q := rfl

/-- The two `SampleInput`s are one proposition: the ZL definitions are the Q20 ones. -/
theorem sampleInput_iff :
    AegisOmega.DiscreteZL.Lift.SampleInput ↔ AegisOmega.Discrete.Lift.SampleInput := Iff.rfl

/-- `TwistSelection` from Alpöge's choice of the prime (the box with `H = |im s|`). -/
theorem twistSelection_of_alpoge : AegisOmega.DiscreteZL.Lift.TwistSelection := by
  intro s β hβ hβs
  have hunit : IsUnit (↑(9239:ℕ):ZMod 18480) := (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
  obtain ⟨d, hd, hbox⟩ := New.exists_entireL_quadTwist_ne_zero |s.im| hβ hunit
    (fun _ h' => residue_class (in_class h'))
  exact ⟨d, hd, fun x hx ξ => hbox ξ x hx.le (by simp), fun ξ => hbox ξ s hβs.le le_rfl⟩

theorem rh_of_samples_via_ZL (h : AegisOmega.Discrete.Lift.SampleInput) : RiemannHypothesis :=
  AegisOmega.DiscreteZL.Lift.rh_of_samples twistSelection_of_alpoge (sampleInput_iff.2 h)

end AegisOmega.LandauZLBridge

/-- Modules of the constants in the dependency cone of `root` (types and values). -/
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
  if s.startsWith "FormalConjecturesUtil.AegisQ20.Aegis" then "AEGIS Q20"
  else if s.startsWith "FormalConjecturesUtil" then "Alpoge (FormalConjecturesUtil, non-Aegis)"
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

#eval report `AegisOmega.DiscreteZL.Lift.rh_of_samples
#eval report `AegisOmega.Discrete.Lift.rh_of_samples
#eval report `AegisOmega.LandauZLBridge.rh_of_samples_via_ZL

#print axioms AegisOmega.LandauZLBridge.sampleInput_iff
#print axioms AegisOmega.LandauZLBridge.twistSelection_of_alpoge
#print axioms AegisOmega.LandauZLBridge.rh_of_samples_via_ZL
#print axioms AegisOmega.DiscreteZL.Lift.rh_of_samples

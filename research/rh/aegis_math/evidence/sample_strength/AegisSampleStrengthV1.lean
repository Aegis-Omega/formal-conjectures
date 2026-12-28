import AegisPure9239V1

/-!
# How strong `SampleInput` is

`grh_of_samples`: under `SampleInput`, no Dirichlet `L`-function modulo `18480` vanishes in
`re s > 1/2`. The twist comes from `joint_selection`, and the Landau step is the body of
`no_zero_of_cap` without its last specialisation to `ψ = 1`. The environment is Mathlib and
the 31 modules of the `joint_selection` closure; no grh-lean module is imported.
-/

namespace AegisOmega.DiscreteZL.Lift
open Finset Filter AegisOmega.GqAnalytic AegisOmega.ZLShim Complex Topology
open scoped ComplexOrder
noncomputable section

theorem grh_of_samples (h : SampleInput) (ψ : DirichletCharacter ℂ 18480) {s : ℂ}
    (hs : 1/2 < s.re) : entL ψ s ≠ 0 := by
  by_cases h₁ : 1 ≤ s.re
  · exact entL_ne_zero ψ h₁
  obtain ⟨β,hβ,hβs⟩ := exists_between hs
  have hβ' := hβs.trans (lt_of_not_ge h₁)
  obtain ⟨d, hd, hreal, hpoint⟩ := KernelMean.Packet.Dyadic.joint_selection s hβ hβs
  have hd' := in_class hd
  obtain ⟨-,hcop⟩ := residue_class hd'
  have : Fact (d:ℕ).Prime := ⟨d.2⟩
  have hd₂ : (d:ℕ) ≠ 2 := by omega
  have hcap : Cap (volume (d:ℕ) 18480) β := cap_of_corners hβ.le (h d hd' β hβ hβ')
  let a := volume (d:ℕ) 18480
  let b := surplus a - a
  have he : embed a = embed (surplus a) - embed b := by ext n; simp [embed,b]
  have hp : 0 ≤ embed b := by
    intro n
    have hle : a n ≤ surplus a n := le_max_left _ _
    exact nonneg_iff.mpr ⟨by simpa only [embed,b,Pi.sub_apply,ofReal_re] using sub_nonneg.mpr hle,
      by simp [embed]⟩
  have hh : Moderate 1 b := by
    have hh' : Moderate 1 a := (slope_small (d:ℕ) 18480 (offset (d:ℕ) 18480)).next
    obtain ⟨C,hc,hr⟩ := hh'
    refine ⟨C,hc,?_⟩
    intro n hn
    refine le_trans (b := |a n|) ?_ (hr n hn)
    simp only [b,Pi.sub_apply,surplus]
    rcases le_total (a n) 0 with hn'|hn'
    · simp [max_eq_right hn']
    · simp [max_eq_left hn']
  have hplus := cap_convergence hcap
  have hv := negative_part hd₂ hcop he hp hβ.le hplus
    (hh.abscissa.trans_lt (EReal.coe_lt_top _)) (fun x hx ψ => hreal x hx ψ)
  exact no_zero_inside hd₂ hcop he hβ.le hplus hv hβs (fun ψ => hpoint ψ) ψ

/-- The principal character gives `RiemannHypothesis` back; this is the `rh_of_samples` route. -/
theorem grh_of_samples_principal (h : SampleInput) {s : ℂ} (hs : 1/2 < s.re) :
    entL (1 : DirichletCharacter ℂ 18480) s ≠ 0 :=
  grh_of_samples h 1 hs

end
end AegisOmega.DiscreteZL.Lift

#print axioms AegisOmega.DiscreteZL.Lift.grh_of_samples

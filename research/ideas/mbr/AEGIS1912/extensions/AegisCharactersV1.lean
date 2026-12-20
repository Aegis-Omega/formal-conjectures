import AegisScaleDataV1
import Lib.Analytic.ZeroSymmetry

/-!
# What the signed estimate says about every character

The arithmetic input is on a *single joint* character sum. The order of a
zero in that sum has one sign after a simultaneous choice of auxiliary prime.
The same data suffice for every height in the given finite box. This file uses
the unconditional quadratic twist selector from Lib/Analytic/QuadraticTwist
and the functional-equation lemma from Lib/Analytic/ZeroSymmetry (Alpöge,
Anthropic readable edition). No GRH, ERH or RH theorem is an input.
-/
namespace AegisOmega.Discrete.Lift
open New Filter DirichletCharacter
open scoped ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

/-- The two abscissas are paid only once, before choosing the character. -/
theorem zero_free_box {d q : ℕ} [Fact d.Prime] [NeZero q] {β H : ℝ}
    (hd : d ≠ 2) (hc : q.Coprime d) (hb : 1/2 ≤ β) (hH : 0 ≤ H)
    (h : Cap (volume d q) β)
    (ht : ∀ s : ℂ, β ≤ s.re → |s.im| ≤ H → twistFree d q s) :
    ∀ s : ℂ, β < s.re → |s.im| ≤ H →
      ∀ χ : DirichletCharacter ℂ q, entireL χ s ≠ 0 := by
  let a := volume d q
  let b := surplus a - a
  have he : embed a = embed (surplus a) - embed b := by ext n; simp [embed,b]
  have hp : 0 ≤ embed b := by
    intro n
    have hle : a n ≤ surplus a n := le_max_left _ _
    exact Complex.nonneg_iff.mpr ⟨by simpa only [embed,b,Pi.sub_apply,Complex.ofReal_re] using sub_nonneg.mpr hle,
      by simp [embed]⟩
  have hh : Moderate 1 b := by
    obtain ⟨C,hc',hC⟩ := (slope_small d q (offset d q)).next
    refine ⟨C,hc',fun n hn => le_trans (b := |a n|) ?_ (hC n hn)⟩
    simp only [b,Pi.sub_apply,surplus]
    rcases le_total (a n) 0 with hn'|hn'
    · simp [max_eq_right hn']
    · simp [max_eq_left hn']
  have hplus := cap_convergence h
  have hv := negative_part hd hc he hp hb hplus (hh.abscissa.trans_lt (EReal.coe_lt_top _))
    (fun x hx => ht x hx.le (by simpa using hH))
  intro s hs hbox
  exact no_zero_inside hd hc he hb hplus hv hs (ht s hs.le hbox)

def allCaps : Prop := ∀ P : Parameters, ∀ β : ℝ, 1/2 < β → Cap (volume P.d P.q₀) β

/-- A class of units at a simultaneous lift of all characters of level m. -/
private def stride (m : ℕ) : ZMod (18480*m) := 9240*(m:ZMod (18480*m)) - 1

private lemma stride_unit (m : ℕ) : IsUnit (stride m) := by
  have hz : (18480:ZMod (18480*m)) * m = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (18480*m)
  refine isUnit_iff_exists_inv.mpr ⟨stride m,?_⟩
  unfold stride
  linear_combination (4620*(m:ZMod (18480*m))-1)*hz

private lemma stride_mod {m d : ℕ} [NeZero m] (h : (d:ZMod (18480*m)) = stride m) :
    d % 8 = 7 ∧ Nat.Coprime (18480*m) d ∧
    (18480*m ∣ 2*(d+1) ∧ ¬18480*m ∣ d+1) := by
  have hm := NeZero.pos m
  have h₁ : ((d+1:ℕ):ZMod (18480*m)) = (↑(9240*m:ℕ) : ZMod (18480*m)) := by
    push_cast
    rw [h,stride,sub_add_cancel]
  rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega : 9240*m < 18480*m)] at h₁
  have ht := Nat.mod_add_div (d+1) (18480*m)
  rw [h₁] at ht
  have h₂ : 8 ∣ d+1 := by
    refine ⟨1155*m+2310*m*((d+1)/(18480*m)),?_⟩
    exact ht.symm.trans (by ring)
  have hc := (ZMod.isUnit_iff_coprime d (18480*m)).mp
    (show IsUnit (d:ZMod (18480*m)) by rw [h]; exact stride_unit m)
  refine ⟨by omega,hc.symm,?_,?_⟩
  · refine ⟨1+2*((d+1)/(18480*m)),?_⟩
    exact (congrArg (2 * ·) ht.symm).trans (by ring)
  · rw [Nat.dvd_iff_mod_eq_zero,h₁]
    omega

/-- Same prime for every character and point of the given box. -/
theorem all_character_box (h : allCaps) (m : ℕ) [NeZero m] {β H : ℝ}
    (hb : 1/2 < β) (hH : 0 ≤ H) :
    ∀ s : ℂ, β < s.re → |s.im| ≤ H → s ≠ 1 →
      ∀ χ : DirichletCharacter ℂ m, χ.LFunction s ≠ 0 := by
  obtain ⟨d,hd,clean⟩ := exists_entireL_quadTwist_ne_zero H hb (stride_unit m)
    (fun _ h' => ⟨(stride_mod h').1,(stride_mod h').2.1⟩)
  obtain ⟨hd₈,hcop,hres⟩ := stride_mod hd
  have : Fact (d:ℕ).Prime := ⟨d.2⟩
  let P : Parameters := ⟨18480*m,d,dvd_mul_right _ _,d.2,hres⟩
  have hz := zero_free_box (by omega : (d:ℕ) ≠ 2) hcop hb.le hH (h P β hb)
    (fun s hs ht ψ => clean ψ s hs ht)
  intro s hs hbox hne χ hf
  have hdiv : m ∣ 18480*m := dvd_mul_left _ _
  let ψ := changeLevel hdiv χ
  have hψ : ψ.LFunction s = 0 := by
    rw [show ψ = changeLevel hdiv χ from rfl, LFunction_changeLevel hdiv χ (.inr hne), hf, zero_mul]
  apply hz s hs hbox ψ
  by_cases h₀ : ψ = 1
  · rw [h₀] at hψ ⊢
    rw [entireL, if_pos rfl, LFunctionTrivChar₁, Function.update_of_ne hne, LFunctionTrivChar, hψ,
      mul_zero]
  · rwa [entireL,if_neg h₀]

theorem strip_of_caps (h : allCaps) {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) (hz : χ.LFunction s = 0) :
    s.re = 1/2 := by
  have right {t : ℂ} (hr : 1/2 < t.re) (hu : t.re < 1) (ψ : DirichletCharacter ℂ m) :
      ψ.LFunction t ≠ 0 := by
    obtain ⟨β,hβ,hβ'⟩ := exists_between hr
    exact all_character_box h m hβ (abs_nonneg t.im) t hβ' le_rfl
      (fun he => hu.ne (by rw [he,Complex.one_re])) ψ
  apply le_antisymm
  · exact le_of_not_gt (fun he => right he ht χ hz)
  · by_contra! hw
    have hn : s ≠ 1 := fun he => ht.ne (by rw [he,Complex.one_re])
    rcases gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero χ s hs.ne' hn hz with hg|hz'
    · rw [gammaFactor] at hg
      split_ifs at hg
      · exact Complex.Gammaℝ_ne_zero_of_re_pos hs hg
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (s:=s+1) (by simp; linarith) hg
    · exact right (t:=1-s) (by simp; linarith) (by simp; linarith) χ⁻¹ hz'

#print axioms zero_free_box
#print axioms all_character_box
#print axioms strip_of_caps
end
end AegisOmega.Discrete.Lift

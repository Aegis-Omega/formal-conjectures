/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copy of FormalConjecturesUtil/AegisQ20/AegisObstructionV1.lean (sha256
999cc9407254fc9dbde1db377c64c446c16bd194596e9975a9cb8610bfd64de2)
for the Landau end over the ZL definitions (HANDOFF §5 Q18).
Changes, made by a script: namespace AegisOmega.Discrete renamed AegisOmega.DiscreteZL;
no `module` keyword, plain imports;
the Alpöge definitions replaced by the ZL ones of the same body (entireL → entL,
logDerivMean → Gq, lambdaKResidueClass → lamK, lambdaKSum → lamSum, primeRemainder →
primeRem; quadTwist is ZL's), and `open New` by the ZL namespace and AegisLandauZLShimV1;
No other line of a proof changed.
-/


import AegisDiscreteZLV1
import AegisLandauZLShimV1


set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# An arithmetic obstruction at the abscissa

The weights and unconditional local facts on logarithmic derivatives are from
Levent Alpöge, readable edition by Anthropic, `New.Reduction.Zeros.PrimeError`;
in this copy from the ZL lane through `AegisLandauZLShimV1`.
Here the analytic continuation is derived from the discrete area. The proof of
the nonnegative series obstruction uses finite truncations and Mathlib series lemmas.
-/

/-! A local Landau argument. Compare a holomorphic continuation with
each of its finite Dirichlet subsums. We use Mathlib's
LSeries.iteratedDeriv_alternating and the *disk* version of positivity,
not a continuation hypothesis on the entire plane. -/

namespace AegisOmega.DiscreteZL
open Complex Finset Filter
open scoped ComplexOrder Topology
noncomputable section

private def trunc (g : ℕ → ℂ) (s : Finset ℕ) (n : ℕ) : ℂ := if n ∈ s then g n else 0

private lemma trunc_sum (g : ℕ → ℂ) (s : Finset ℕ) (z : ℂ) :
    LSeries (trunc g s) z = ∑ i ∈ s, LSeries.term g z i := by
  rw [LSeries,tsum_eq_sum (s := s)]
  · exact sum_congr rfl fun i hi => by simp only [LSeries.term_def,trunc,if_pos hi]
  · intro i hi
    simp [LSeries.term_def,trunc,hi]

private lemma trunc_diff (g : ℕ → ℂ) (s : Finset ℕ) :
    Differentiable ℂ (LSeries (trunc g s)) := by
  rw [funext (trunc_sum g s)]
  apply Differentiable.fun_sum
  intro i _
  by_cases hi : i = 0
  · simp [hi,LSeries.term_def]
  have hi' : (i:ℂ) ≠ 0 := by exact_mod_cast hi
  have h : Differentiable ℂ (fun z : ℂ => (i:ℂ)^z) := differentiable_id.const_cpow (Or.inl hi')
  simp only [LSeries.term_def,if_neg hi]
  exact (differentiable_const _).div h fun z => Complex.cpow_ne_zero_iff.mpr (Or.inl hi')

private lemma trunc_eventually (g : ℕ → ℂ) (s : Finset ℕ) :
    trunc g s =ᶠ[atTop] 0 := by
  filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
  have h : n ∉ s := fun he => hn.not_ge (Finset.le_sup (f := id) he)
  simp [trunc,h]

private lemma nonneg_left {H : ℂ → ℂ} {x y r : ℝ}
    (hd : DifferentiableOn ℂ H (Metric.ball (x:ℂ) r))
    (hder : ∀ n, 0 ≤ (-1)^n * iteratedDeriv n H (x:ℂ))
    (hy : y ≤ x) (hxy : x-y < r) : 0 ≤ H (y:ℂ) := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => H (-z)) (Metric.ball (-(x:ℂ)) r) := by
    refine hd.comp differentiable_neg.differentiableOn ?_
    intro z hz
    rw [Metric.mem_ball,← dist_neg_neg (-z),neg_neg]
    exact hz
  have ht : ∀ n, 0 ≤ iteratedDeriv n (fun z => H (-z)) (-(x:ℂ)) := by
    intro n
    simpa only [iteratedDeriv_comp_neg,neg_neg,smul_eq_mul] using hder n
  have hlo : -(x:ℂ) ≤ -(y:ℂ) := neg_le_neg (by exact_mod_cast hy)
  have hhi : -(y:ℂ) ∈ Metric.ball (-(x:ℂ)) r := by
    rw [Metric.mem_ball,dist_neg_neg,dist_comm,dist_eq,← ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hy)]
    exact hxy
  simpa only [neg_neg] using hf.nonneg_of_iteratedDeriv_nonneg ht hlo hhi

set_option maxHeartbeats 750000 in
/-- An absolutely convergent nonnegative Dirichlet series cannot have
a regular analytic continuation across its finite real abscissa. -/
theorem landau {g : ℕ → ℂ} (hg : 0 ≤ g) {a : ℝ}
    (ha : LSeries.abscissaOfAbsConv g = a) {H : ℂ → ℂ}
    (han : AnalyticAt ℂ H (a:ℂ))
    (he : ∀ᶠ z : ℂ in 𝓝 (a:ℂ), a < z.re → H z = LSeries g z) : False := by
  have hh := han.eventually_analyticAt.and he
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hh
  let x := a+r/4
  let y := a-r/4
  have hax : a < x := by dsimp [x]; linarith
  have hya : y < a := by dsimp [y]; linarith
  have hsub : Metric.ball (x:ℂ) (3*r/4) ⊆ Metric.ball (a:ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    refine (dist_triangle z (x:ℂ) (a:ℂ)).trans_lt ?_
    rw [dist_eq (x:ℂ),← ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hax.le)]
    dsimp [x] at *
    linarith
  have hsum : LSeriesSummable g (y:ℂ) := by
    refine summable_norm_iff.mp (summable_of_sum_le (c := (H y).re)
      (fun n => norm_nonneg _) ?_)
    intro s
    let u := trunc g s
    have hu := trunc_eventually g s
    have hn : 0 ≤ g-u := by
      intro n
      simp only [Pi.zero_apply,Pi.sub_apply,u,trunc]
      split
      · simp
      · rw [sub_zero]; exact hg n
    have hq : LSeries.abscissaOfAbsConv (g-u) = a := by
      rw [← ha]
      exact LSeries.abscissaOfAbsConv_congr' (by
        filter_upwards [hu] with i hi
        simp [u,hi])
    have hd : DifferentiableOn ℂ (fun z => H z - LSeries u z) (Metric.ball (x:ℂ) (3*r/4)) :=
      (show DifferentiableOn ℂ H _ from fun z hz =>
        (hs (hsub hz)).1.differentiableAt.differentiableWithinAt).sub (trunc_diff g s).differentiableOn
    have heq : (fun z => H z - LSeries u z) =ᶠ[𝓝 (x:ℂ)] LSeries (g-u) := by
      have hop : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [Metric.ball_mem_nhds (x:ℂ) (show 0 < 3*r/4 by positivity),
        hop.mem_nhds (show (x:ℂ) ∈ _ from hax)] with z hz hzz
      have hzg : LSeriesSummable g z :=
        LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rw [ha]; exact EReal.coe_lt_coe_iff.mpr hzz)
      have hzu : LSeriesSummable u z :=
        LSeriesSummable_zero.congr' z hu.symm
      rw [LSeries_sub hzg hzu,(hs (hsub hz)).2 hzz]
    have hd' : ∀ n, 0 ≤ (-1)^n * iteratedDeriv n (fun z => H z - LSeries u z) x := by
      intro n
      rw [heq.iteratedDeriv_eq n]
      exact LSeries.iteratedDeriv_alternating hn (by rw [hq]; exact EReal.coe_lt_coe_iff.mpr hax) n
    have hb : x-y < 3*r/4 := by dsimp [x,y]; linarith only [hr]
    have hv : LSeries u (y:ℂ) ≤ H (y:ℂ) :=
      sub_nonneg.mp (nonneg_left (x := x) (y := y) hd hd' (hya.trans hax).le hb)
    have hv' := (Complex.le_def.mp hv).1
    rw [trunc_sum,Complex.re_sum] at hv'
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hv'
    have hi : 0 ≤ LSeries.term g (y:ℂ) i := LSeries.term_nonneg (hg i) y
    exact (Complex.re_eq_norm.mpr hi).symm
  have hle := hsum.abscissaOfAbsConv_le
  rw [ha,ofReal_re,EReal.coe_le_coe_iff] at hle
  exact hya.not_ge hle

end
end AegisOmega.DiscreteZL

namespace AegisOmega.DiscreteZL
noncomputable section
open Complex
variable {l : ℕ} {f : ℕ → ℂ}
lemma shifted {c : ℝ}
    (hf : LSeries.abscissaOfAbsConv f ≤ ((c+l:ℝ):EReal)) :
    DifferentiableOn ℂ (fun s => LSeries f (s+l)) {s : ℂ | c < s.re} := by
  apply (LSeries_differentiableOn f).comp (differentiable_id.add_const (l:ℂ)).differentiableOn
  intro s hs
  change c < s.re at hs
  exact hf.trans_lt (EReal.coe_lt_coe_iff.mpr (by simp [hs]))

end
end AegisOmega.DiscreteZL

/-! The centred twist target from the Alpöge finite prime-sum comparison.
The slope removed from the discrete area includes a harmonic correction. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

open AegisOmega.GqAnalytic AegisOmega.ZLShim
variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

open ArithmeticFunction vonMangoldt

def density (q : ℕ) : ℝ := (q.totient : ℝ)⁻¹

lemma density_pos : 0 < density q := by
  have hp := Nat.totient_pos.mpr (NeZero.pos q)
  exact inv_pos.mpr (Nat.cast_pos.mpr hp)

def flow (n : ℕ) : ℝ := if n = 0 then 0 else lamK d q n - density q

def offset : ℝ := (Gq d q 1).re + density q * (1 - Real.eulerMascheroniConstant)

def volume := area (flow d q) (offset d q)

omit [NeZero q] in
lemma flow_zero : flow d q 0 = 0 := if_pos rfl

lemma inv_sum (n : ℕ) : ∑ i ∈ Ioc 0 n, (i:ℝ)⁻¹ = harmonic n := by
  rw [harmonic_eq_sum_Icc,show Ioc 0 n = Icc 1 n by ext; simp; omega]
  push_cast
  rfl

omit [NeZero q] in
lemma harmonic_shift (n : ℕ) :
    harmonicMass (flow d q) n = harmonicMass (lamK d q) n -
      density q * harmonic n := by
  rw [← inv_sum]
  unfold harmonicMass pref
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  change flow d q i / i = _ - _
  rw [flow,if_neg (mem_Ioc.mp hi).1.ne',sub_div,div_eq_mul_inv (density q)]

lemma small_log {f : ℕ → ℝ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ n : ℕ, 0 < n → |f n| ≤ A * Real.log n + B) : Moderate 0 f := by
  refine ⟨A*4+B,by positivity,fun n hn => ?_⟩
  simp only [Nat.cast_zero,zero_add]
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ := Real.one_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 1/4)
  have h₃ := Real.log_le_rpow_div (by positivity : (0:ℝ) ≤ n) (by norm_num : (0:ℝ) < 1/4)
  exact (h n hn).trans (by linarith [mul_le_mul_of_nonneg_left h₃ ha,
    mul_le_mul_of_nonneg_left h₂ hb])

lemma flow_small : Moderate 0 (flow d q) := by
  refine small_log zero_le_two (density_pos q).le fun n hn => ?_
  rw [flow,if_neg hn.ne']
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (lambdaKResidueClass_nonneg ..),abs_of_pos (density_pos q)]
  exact add_le_add_left ((lambdaKResidueClass_le_two_mul_vonMangoldt n).trans
    (mul_le_mul_of_nonneg_left vonMangoldt_le_log zero_le_two)) _

lemma slope_small (c : ℝ) : Moderate 0 (slope (flow d q) c) := by
  have hp := density_pos q
  refine small_log (by positivity : 0 ≤ 4 + density q) (by positivity : 0 ≤ density q + |c|)
    fun n hn => ?_
  rw [slope,if_neg hn.ne',harmonic_shift]
  have hlo : 0 ≤ harmonicMass (lamK d q) n := by
    unfold harmonicMass pref
    exact sum_nonneg fun i _ => div_nonneg (lambdaKResidueClass_nonneg d q i) (Nat.cast_nonneg i)
  have hhi : harmonicMass (lamK d q) n ≤ 4 * Real.log n := by
    refine le_trans (b := 2 * ∑ i ∈ Ioc 0 n, vonMangoldt i / i) ?_
      (by linarith [AegisOmega.ZLShim.sum_vonMangoldt_div_le n])
    unfold harmonicMass pref
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (lambdaKResidueClass_le_two_mul_vonMangoldt _) (by positivity)
  have hb : 0 ≤ (harmonic n : ℝ) := by rw [← inv_sum]; exact sum_nonneg fun i _ => by positivity
  have ht := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) hp.le
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn'
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hp.le hb, abs_nonneg c, le_abs_self c, neg_le_abs c]

#print axioms flow_small
#print axioms slope_small

end
end AegisOmega.DiscreteZL.Lift

/-! Exact change of normalization at a sampled integer. Keeping this
edge term is essential: changing the harmonic slope by a fixed
nonzero constant would cost order n, above the critical scale. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

open AegisOmega.GqAnalytic AegisOmega.ZLShim
variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

lemma prime_node (n : ℕ) :
    ((n:ℝ)+1) * primeRem d q ((n:ℝ)+1) =
        ((n:ℝ)+1) * harmonicMass (lamK d q) n -
        pref (lamK d q) n -
        ((n:ℝ)+1) * (density q * Real.log (n+1) + (Gq d q 1).re) := by
  have hp : (n:ℝ)+1 ≠ 0 := by positivity
  have hh : (∑ i ∈ Ioc 0 (n+1), lamK d q i / i * i) =
      pref (lamK d q) (n+1) := by
    unfold pref
    refine sum_congr rfl fun i hi => div_mul_cancel₀ _ ?_
    exact Nat.cast_ne_zero.mpr (mem_Ioc.mp hi).1.ne'
  have hh' : harmonicMass (lamK d q) (n+1) =
      harmonicMass (lamK d q) n + lamK d q (n+1) / ↑(n+1:ℕ) :=
    prefix_succ _ _
  simp only [primeRem,lamSum, Nat.floor_add_one (Nat.cast_nonneg n),Nat.floor_natCast,
    pow_zero,pow_one,mul_one,div_one,show Icc 1 (n+1) = Ioc 0 (n+1) by ext; simp; omega]
  rw [hh,prefix_succ]
  unfold harmonicMass pref at hh' ⊢
  rw [hh',Nat.cast_succ,density]
  rw [div_eq_mul_inv (Real.log _)]
  field_simp
  ring

omit [NeZero q] in
lemma pref_flow (n : ℕ) :
    pref (flow d q) n = pref (lamK d q) n - n * density q := by
  induction n with
  | zero => simp [prefix_zero]
  | succ n ih =>
    rw [prefix_succ,ih,prefix_succ,flow,if_neg (Nat.succ_ne_zero _),Nat.cast_succ]
    ring

open Real

def centre : ℝ := (Gq d q 1).re - density q * eulerMascheroniConstant

theorem normalize (n : ℕ) :
    volume d q n - (((n:ℝ)+1) * primeRem d q ((n:ℝ)+1) + centre d q) =
    density q * (((n:ℝ)+1) * (eulerMascheroniConstant - eulerMascheroniSeq n)) := by
  rw [volume,area_formula,harmonic_shift,pref_flow,prime_node,centre,offset,eulerMascheroniSeq]
  ring

theorem node_interval (n : ℕ) :
    volume d q n - (((n:ℝ)+1) * primeRem d q ((n:ℝ)+1) + centre d q) ∈
      Set.Ioo 0 (density q) := by
  rw [normalize]
  have hp := density_pos q
  have hlo := sub_pos.mpr (eulerMascheroniSeq_lt_eulerMascheroniConstant n)
  refine ⟨by positivity, ?_⟩
  have h := eulerMascheroniConstant_lt_eulerMascheroniSeq' (n+1)
  rw [eulerMascheroniSeq',if_neg (Nat.succ_ne_zero _),harmonic_succ] at h
  push_cast at h
  apply mul_lt_of_lt_one_right hp
  have hz : 0 < (n:ℝ)+1 := by positivity
  rw [eulerMascheroniSeq,mul_comm,← lt_div_iff₀ hz,one_div]
  linarith

#print axioms node_interval

end
end AegisOmega.DiscreteZL.Lift

/-! Compare germs on the open half-plane. There is no need to
remove an unproved zero-free strip from the domain, or to assign
any particular value to a logarithmic derivative at a pole. -/

namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

open Complex Topology

lemma meromorphic_path {U : Set ℂ} (hu : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) {z : ℂ} (hz : z ∈ U)
    (he : f =ᶠ[𝓝 z] g) {w : ℂ} (hw : w ∈ U) : f =ᶠ[𝓝[≠] w] g := by
  let A := {x | ∀ᶠ y in 𝓝[≠] x, f y = g y}
  let B := {x | ∀ᶠ y in 𝓝[≠] x, f y ≠ g y}
  have ho : IsOpen A := isOpen_setOfPred_eventually_nhdsWithin
  have hp : IsOpen B := isOpen_setOfPred_eventually_nhdsWithin
  have hc : U ⊆ A ∪ B := by
    intro x hx
    by_cases h : f =ᶠ[𝓝[≠] x] g
    · exact .inl h
    right
    exact not_frequently.mp (mt ((hf x hx).frequently_eq_iff_eventuallyEq (hg x hx)).mp h)
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change ∀ᶠ y in 𝓝[≠] x, f y = g y at hx
    change ∀ᶠ y in 𝓝[≠] x, f y ≠ g y at hy
    obtain ⟨y,hy₁,hy₂⟩ := (Filter.Eventually.and hx hy).exists
    exact hy₂ hy₁
  exact hu.subset_left_of_subset_union ho hp hd hc
    ⟨z,hz,he.filter_mono nhdsWithin_le_nhds⟩ hw

open AegisOmega.GqAnalytic AegisOmega.ZLShim
variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

def residual (s : ℂ) : ℂ :=
  (density q:ℂ) * (1-riemannZeta₀ s) - correction (flow d q) (offset d q) s

def numerator (s : ℂ) : ℂ := Gq d q s + residual d q s

lemma residual_analytic {s : ℂ} (hs : 1/2 < s.re) : AnalyticAt ℂ (residual d q) s := by
  have h : DifferentiableOn ℂ (residual d q) etaDomain :=
    ((differentiableOn_const _).mul ((differentiableOn_const _).sub
      differentiable_riemannZeta₀.differentiableOn)).sub
        (correction_diff (flow_small d q) (slope_small d q _))
  exact h.analyticAt (isOpen_lt continuous_const continuous_re |>.mem_nhds hs)

lemma numerator_one (hd : d ≠ 2) (hcop : q.Coprime d) : numerator d q 1 = 0 := by
  rw [numerator,residual,correction_one (flow_small d q) (slope_small d q _),
    riemannZeta₀_one,offset]
  push_cast
  rw [ofReal_re_logDerivMean_one hd hcop]
  ring

lemma numerator_meromorphic {s : ℂ} (hs : 1/2 < s.re) : MeromorphicAt (numerator d q) s := by
  refine MeromorphicAt.add ?_ (residual_analytic d q hs).meromorphicAt
  unfold Gq
  apply MeromorphicAt.div
  · apply MeromorphicAt.sub
    · refine MeromorphicAt.fun_sum fun ψ _ => ?_
      exact ((analyticAt_entireL (quadTwist ψ d) s).deriv.meromorphicAt.div
        (analyticAt_entireL (quadTwist ψ d) s).meromorphicAt).sub
          ((analyticAt_entireL ψ s).deriv.meromorphicAt.div (analyticAt_entireL ψ s).meromorphicAt)
    · exact analyticAt_const.meromorphicAt
  · exact analyticAt_const.meromorphicAt

#print axioms meromorphic_path
#print axioms numerator_one
#print axioms numerator_meromorphic

end
end AegisOmega.DiscreteZL.Lift

/-! Discrete continuation identity for a difference of two Dirichlet series.
The only input on twisted L-functions here is character orthogonality
on the original half-plane of absolute convergence. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

open AegisOmega.GqAnalytic AegisOmega.ZLShim
variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

open Complex Topology

lemma translate (hd : d ≠ 2) (hcop : q.Coprime d) {s : ℂ} (hs : 4 < s.re) :
    numerator d q s = s * (s-1) * LSeries (embed (volume d q)) (s+1) := by
  have hs' : 1 < s.re := by linarith
  have h₁ : s-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs')
  have h₂ : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hl : LSeriesSummable (embed (flow d q)) s :=
    (flow_small d q).sum (by simp; linarith)
  have hz : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs'
  have he : LSeries (fun n => (lamK d q n : ℂ)) s =
      LSeries (embed (flow d q) + (density q:ℂ) • (1:ℕ → ℂ)) s := by
    refine LSeries_congr (fun {n} hn => ?_) s
    simp [embed,flow,hn]
  rw [LSeries_add hl (hz.smul _), LSeries_smul, LSeries_one_eq_riemannZeta hs',
    riemannZeta_eq_inv_sub_add (sub_ne_zero.mp h₁),
    LSeries_lambdaKResidueClass_eq_add_logDerivMean hd hcop hs',
    tilt (flow_small d q) (flow_zero d q) (slope_small d q (offset d q)) hs] at he
  have haux : s/((q.totient:ℂ)*(s-1)) = (density q:ℂ) * (1 + (s-1)⁻¹) := by
    simp only [density,ofReal_inv,ofReal_natCast]
    field_simp
    ring
  rw [haux] at he
  unfold numerator residual volume
  linear_combination he

def output (f g : ℕ → ℂ) (z : ℂ) := z * (z-1) * (LSeries f (z+1) - LSeries g (z+1))

variable {f g : ℕ → ℂ} {c : ℝ}

lemma analytic_output
    (hf : LSeries.abscissaOfAbsConv f ≤ ((c+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv g ≤ ((c+1:ℝ):EReal))
    {s : ℂ} (hs : c < s.re) : AnalyticAt ℂ (output f g) s := by
  have ha {h : ℕ → ℂ} (hh : LSeries.abscissaOfAbsConv h ≤ ((c+1:ℝ):EReal)) :
      AnalyticAt ℂ (fun z => LSeries h (z+1)) s := by
    have hj := shifted (l:=1) (c:=c) (f:=h) (by simpa using hh)
    simpa using hj.analyticAt (isOpen_lt continuous_const continuous_re |>.mem_nhds hs)
  exact (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul ((ha hf).sub (ha hg))

theorem germ (hd : d ≠ 2) (hcop : q.Coprime d)
    (ha : embed (volume d q) = f-g)
    (hc : 1/2 ≤ c)
    (hf : LSeries.abscissaOfAbsConv f ≤ ((c+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv g ≤ ((c+1:ℝ):EReal))
    {s : ℂ} (hs : c < s.re) : numerator d q =ᶠ[𝓝[≠] s] output f g := by
  let x : ℝ := max 4 c + 1
  have hx : 4 < (x:ℂ).re := by rw [ofReal_re]; dsimp [x]; linarith [le_max_left (4:ℝ) c]
  have hx' : c < (x:ℂ).re := by rw [ofReal_re]; dsimp [x]; linarith [le_max_right (4:ℝ) c]
  refine meromorphic_path (convex_halfSpace_re_gt c).isPreconnected
    (fun z hz => numerator_meromorphic d q (hc.trans_lt hz))
    (fun z hz => (analytic_output hf hg hz).meromorphicAt) (z := (x:ℂ)) hx' ?_ hs
  filter_upwards [isOpen_lt continuous_const continuous_re |>.mem_nhds hx',
    isOpen_lt continuous_const continuous_re |>.mem_nhds hx] with z hz hz'
  change c < z.re at hz
  change 4 < z.re at hz'
  have hb : ((c+1:ℝ):EReal) < ((z+1).re:EReal) := EReal.coe_lt_coe_iff.mpr (by simp [hz])
  rw [translate d q hd hcop hz',ha,LSeries_sub
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (hf.trans_lt hb))
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re (hg.trans_lt hb))]
  rfl

#print axioms translate
#print axioms germ

end
end AegisOmega.DiscreteZL.Lift

/-! Untwisted zeros add with the same sign. We use precisely the
finite-character residue identity of New.Reduction.Zeros.PrimeError
(Davenport orthogonality), without its continuous-transform criterion. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

open AegisOmega.GqAnalytic AegisOmega.ZLShim
variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

open Complex Topology

def twistFree (s : ℂ) : Prop :=
  ∀ ψ : DirichletCharacter ℂ q, entL (quadTwist ψ d) s ≠ 0

def countZeros (q : ℕ) [NeZero q] (s : ℂ) : ℕ :=
  ∑ ψ : DirichletCharacter ℂ q, analyticOrderNatAt (entL ψ) s

def leading (q : ℕ) [NeZero q] (s : ℂ) : ℝ :=
  -((countZeros q s : ℝ) / q.totient)

theorem leading_term {s : ℂ} (hs : 1/2 < s.re) (ht : twistFree d q s) :
    Tendsto (fun z : ℂ => (z-s) * numerator d q z) (𝓝[≠] s) (𝓝 (leading q s : ℂ)) := by
  have he (ψ : DirichletCharacter ℂ q) :
      analyticOrderNatAt (entL (quadTwist ψ d)) s = 0 :=
    (analyticOrderNatAt_entireL_eq_zero_iff _ _).mpr (ht ψ)
  have h₁ := tendsto_sub_mul_logDerivMean (d:=d) (q:=q) s
  have h₂ : Tendsto (fun z : ℂ => (z-s)*residual d q z) (𝓝[≠] s) (𝓝 0) := by
    have h : ContinuousAt (fun z => (z-s)*residual d q z) s :=
      (continuousAt_id.sub continuousAt_const).mul (residual_analytic d q hs).continuousAt
    simpa only [sub_self, zero_mul] using h.continuousWithinAt (s:={s}ᶜ) |>.tendsto
  simpa only [numerator,mul_add,he,Nat.cast_zero,zero_sub,sum_neg_distrib,neg_div,add_zero,
    leading,countZeros,ofReal_neg,ofReal_div,ofReal_natCast,Nat.cast_sum,ofReal_sum] using h₁.add h₂

theorem zero_count {s : ℂ} (hc : 0 ≤ leading q s) :
    ∀ ψ : DirichletCharacter ℂ q, entL ψ s ≠ 0 := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hn : countZeros q s = 0 := by
    by_contra hne
    have h' : 0 < ((countZeros q s):ℝ) / q.totient :=
      div_pos (by exact_mod_cast Nat.pos_of_ne_zero hne) hp
    exact hc.not_gt (neg_neg_of_pos h')
  intro ψ
  rw [← analyticOrderNatAt_entireL_eq_zero_iff]
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f := fun χ : DirichletCharacter ℂ q =>
    analyticOrderNatAt (entL χ) s) (fun _ _ => Nat.zero_le _) (mem_univ ψ)).trans hn.le)

lemma numerator_regular {s : ℂ} (hs : 1/2 < s.re)
    (ht : twistFree d q s) (hc : 0 ≤ leading q s) : AnalyticAt ℂ (numerator d q) s := by
  apply AnalyticAt.add _ (residual_analytic d q hs)
  have h := zero_count q hc
  unfold twistFree at ht
  fun_prop (disch := first | apply h | apply ht) [Gq, logDeriv]

variable {d q} {c : ℝ} {f g : ℕ → ℂ}

theorem no_zero_inside (hd : d ≠ 2) (hcop : q.Coprime d)
    (ha : embed (volume d q) = f-g)
    (hc : 1/2 ≤ c)
    (hf : LSeries.abscissaOfAbsConv f ≤ ((c+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv g ≤ ((c+1:ℝ):EReal))
    {s : ℂ} (hs : c < s.re) (ht : twistFree d q s) :
    ∀ ψ : DirichletCharacter ℂ q, entL ψ s ≠ 0 := by
  have h : ContinuousAt (fun z => (z-s)*output f g z) s :=
    (continuousAt_id.sub continuousAt_const).mul (analytic_output hf hg hs).continuousAt
  have hu : Tendsto (fun z : ℂ => (z-s) * numerator d q z) (𝓝[≠] s) (𝓝 0) := by
    refine Tendsto.congr' ?_ (show Tendsto (fun z => (z-s)*output f g z) (𝓝[≠] s) (𝓝 0) from ?_)
    · filter_upwards [germ d q hd hcop ha hc hf hg hs] with z hz using by rw [hz]
    · simpa only [sub_self,zero_mul] using h.continuousWithinAt (s:={s}ᶜ) |>.tendsto
  have he := tendsto_nhds_unique hu (leading_term d q (hc.trans_lt hs) ht)
  apply zero_count q
  exact le_of_eq (ofReal_injective (by rw [ofReal_zero,he]))

#print axioms leading_term
#print axioms no_zero_inside

end
end AegisOmega.DiscreteZL.Lift

/-! Landau boundary test. The real right-hand limit of (s-c)N(s)
is nonnegative when the negative part first becomes singular at
c+1 with 1/2<c<1. A zero of the untwisted product would force a
strictly negative value. No assertion on real zeros is assumed. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

open AegisOmega.GqAnalytic AegisOmega.ZLShim Complex Topology
open scoped ComplexOrder
variable {d q : ℕ} [Fact d.Prime] [NeZero q] {c β : ℝ} {f g : ℕ → ℂ}

lemma interior_value (hd : d ≠ 2) (hcop : q.Coprime d)
    (ha : embed (volume d q) = f-g)
    (hc : 1/2 ≤ c)
    (hf : LSeries.abscissaOfAbsConv f ≤ ((c+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv g ≤ ((c+1:ℝ):EReal))
    {s : ℂ} (hs : c < s.re) (hn : AnalyticAt ℂ (numerator d q) s) :
    numerator d q s = output f g s := by
  have hv := hn.continuousAt.continuousWithinAt (s := {s}ᶜ)
  have hu := (analytic_output hf hg hs).continuousAt.continuousWithinAt (s := {s}ᶜ)
  exact tendsto_nhds_unique hv.tendsto
    (hu.tendsto.congr' (germ d q hd hcop ha hc hf hg hs).symm)

lemma from_right (x : ℝ) :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] x) (𝓝[≠] (x:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨continuous_ofReal.continuousAt.continuousWithinAt.tendsto,?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact fun h => (show x < y from hy).ne' (ofReal_injective h)

lemma positives {x : ℝ} (hf : LSeries.abscissaOfAbsConv f < ((x+1:ℝ):EReal)) :
    AnalyticAt ℂ (fun s => LSeries f (s+1)) (x:ℂ) := by
  exact (LSeries_analyticOnNhd f ((x:ℂ)+1) (by
    change LSeries.abscissaOfAbsConv f < (((x:ℂ)+1).re:EReal)
    simpa using hf)).comp (f:=fun z : ℂ => z+1) (analyticAt_id.add analyticAt_const)

theorem edge_regular (hd : d ≠ 2) (hcop : q.Coprime d)
    (ha : embed (volume d q) = f-g) (hn : 0 ≤ g)
    (hc : 1/2 < c)
    (hf : LSeries.abscissaOfAbsConv f < ((c+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv g ≤ ((c+1:ℝ):EReal))
    (ht : twistFree d q c) :
    AnalyticAt ℂ (numerator d q) (c:ℂ) := by
  by_cases h : 1 ≤ c
  · exact (analyticAt_logDerivMean_of_one_le_re d q
      (s:=c) h).add (residual_analytic d q hc)
  have hsub : Tendsto (fun t : ℝ => (t:ℂ) - c) (𝓝[>] c) (𝓝 0) := by
    simpa using ((from_right c).mono_right nhdsWithin_le_nhds).sub_const (c:ℂ)
  let l (s : ℂ) := s*(s-1)*LSeries f (s+1)
  have hl : ContinuousAt l (c:ℂ) :=
    (continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).mul
      (positives hf).continuousAt
  have hu : Tendsto (fun t : ℝ => ((t:ℂ)-c)*l t) (𝓝[>] c) (𝓝 0) := by
    simpa using hsub.mul (hl.tendsto.comp ((from_right c).mono_right nhdsWithin_le_nhds))
  have hv := (leading_term d q (s:=c) hc ht).comp (from_right c)
  apply numerator_regular d q hc ht
  rw [← ofReal_re (leading q c),← zero_re]
  refine le_of_tendsto_of_tendsto (continuous_re.continuousAt.tendsto.comp hu)
    (continuous_re.continuousAt.tendsto.comp hv) ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (lt_of_not_ge h)),
    (from_right c).eventually (numerator_meromorphic d q (s:=c) hc).eventually_analyticAt]
    with t hct ht₁ hnat
  change c < t at hct
  change t < 1 at ht₁
  have hv' : 0 ≤ LSeries g ((t:ℂ)+1) := by
    rw [← ofReal_one, ← ofReal_add]
    exact tsum_nonneg fun i => LSeries.term_nonneg (hn i) _
  change (((t:ℂ)-c)*l t).re ≤ (((t:ℂ)-c)*numerator d q t).re
  rw [interior_value hd hcop ha hc.le hf.le hg hct hnat]
  simp only [output,l,mul_re,mul_im,sub_re,sub_im,one_re,one_im,ofReal_re,ofReal_im,
    sub_zero,zero_mul,mul_zero,add_zero]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hct.le)
  exact mul_le_mul_of_nonpos_left (sub_le_self _ (nonneg_iff.mp hv').1)
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))

#print axioms edge_regular

end
end AegisOmega.DiscreteZL.Lift

/-! Passing the abscissa of the negative part. At c=1 division by
s-1 is via dslope, justified by the exact discrete identity at 1. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

open AegisOmega.GqAnalytic AegisOmega.ZLShim Complex Topology
open scoped ComplexOrder
variable {d q : ℕ} [Fact d.Prime] [NeZero q] {c β : ℝ} {f g : ℕ → ℂ}

lemma left_forbidden (hd : d ≠ 2) (hcop : q.Coprime d)
    (ha : embed (volume d q) = f-g) (hn : 0 ≤ g)
    (hc : 1/2 < c)
    (hf : LSeries.abscissaOfAbsConv f < ((c+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv g = ((c+1:ℝ):EReal))
    (ht : twistFree d q c) : False := by
  have hr := edge_regular hd hcop ha hn hc hf hg.le ht
  have hr₁ : AnalyticAt ℂ (numerator d q) 1 :=
    (analyticAt_logDerivMean_of_one_le_re d q (by simp)).add (residual_analytic d q (by norm_num))
  have hj : AnalyticAt ℂ (dslope (numerator d q) 1) (c:ℂ) := by
    have hU := isOpen_analyticAt ℂ (numerator d q)
    exact ((Complex.differentiableOn_dslope (hU.mem_nhds hr₁)).mpr
      (show DifferentiableOn ℂ (numerator d q) _ from
        fun z (h : AnalyticAt ℂ (numerator d q) z) =>
          h.differentiableAt.differentiableWithinAt)).analyticAt (hU.mem_nhds hr)
  let t := fun z : ℂ => z-1
  have hx : t (↑(c+1:ℝ)) = (c:ℂ) := by simp [t]
  have ht₀ : AnalyticAt ℂ t (↑(c+1:ℝ)) := analyticAt_id.sub analyticAt_const
  have ht₁ : t (↑(c+1:ℝ)) ≠ 0 := by rw [hx]; exact ofReal_ne_zero.mpr (by linarith)
  let H := fun z : ℂ => LSeries f z - dslope (numerator d q) 1 (t z) / t z
  have haH : AnalyticAt ℂ H (↑(c+1:ℝ)) := by
    rw [← hx] at hj
    exact (LSeries_analyticOnNhd f _ (by simpa using hf)).sub
      ((hj.comp (f:=t) ht₀).div ht₀ ht₁)
  apply landau hn hg haH
  have ht₂ : AnalyticAt ℂ (numerator d q) (t (↑(c+1:ℝ))) := hx.symm ▸ hr
  have hn₁ : ∀ᶠ z in 𝓝 (↑(c+1:ℝ) : ℂ), c+1 < z.re → t z ≠ 1 := by
    by_cases he : (c:ℂ) = 1
    · have he' : c = 1 := by exact_mod_cast he
      refine Eventually.of_forall fun z hz hz' => ?_
      have h₁ := congrArg re hz'
      simp only [t,sub_re,one_re] at h₁
      linarith
    filter_upwards [ht₀.continuousAt.eventually_ne (by rw [hx]; exact he)] with z hz _ using hz
  filter_upwards [ht₀.continuousAt.tendsto.eventually ht₂.eventually_analyticAt,
    ht₀.continuousAt.eventually_ne ht₁, hn₁] with z hz hz₀ hz₁
  intro hz'
  specialize hz₁ hz'
  have hc' : c < (t z).re := by unfold t; rw [sub_re,one_re]; linarith
  have hv := interior_value hd hcop ha hc.le hf.le hg.le hc' hz
  have hzt : t z + 1 = z := sub_add_cancel _ _
  dsimp only [H]
  rw [dslope_of_ne _ hz₁,slope_def_field,numerator_one d q hd hcop,hv,output,hzt,sub_zero]
  have hsub := sub_ne_zero.mpr hz₁
  field_simp
  ring

theorem negative_part (hd : d ≠ 2) (hcop : q.Coprime d)
    (ha : embed (volume d q) = f-g) (hn : 0 ≤ g)
    (hc : 1/2 ≤ β)
    (hf : LSeries.abscissaOfAbsConv f ≤ ((β+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv g < ⊤)
    (ht : ∀ x : ℝ, β < x → twistFree d q x) :
    LSeries.abscissaOfAbsConv g ≤ ((β+1:ℝ):EReal) := by
  by_contra! hb
  generalize e : LSeries.abscissaOfAbsConv g = r at hb hg
  cases r with
  | bot => exact not_lt_of_ge bot_le hb
  | top => exact lt_irrefl _ hg
  | coe a =>
    have hu : β < a-1 := by linarith [EReal.coe_lt_coe_iff.mp hb]
    exact left_forbidden hd hcop ha hn (hc.trans_lt hu) (by simpa using hf.trans_lt hb)
      (by simpa using e) (ht _ hu)

#print axioms negative_part

end
end AegisOmega.DiscreteZL.Lift

/-! Nonnegative-envelope estimate with just one exponent β and
one auxiliary prime d. Both may be chosen for the zero under test. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

open AegisOmega.GqAnalytic AegisOmega.ZLShim Complex Topology DirichletCharacter
open scoped ComplexOrder
variable {d q : ℕ} [Fact d.Prime] [NeZero q] {c β : ℝ} {f g : ℕ → ℂ}

def Cap (a : ℕ → ℝ) (β : ℝ) := ∃ C : ℝ, 0 ≤ C ∧
  ∀ᶠ n : ℕ in atTop, a n ≤ C * (n:ℝ)^β

def surplus (a : ℕ → ℝ) (n : ℕ) := max (a n) 0

lemma cap_convergence {a : ℕ → ℝ} (h : Cap a β) :
    LSeries.abscissaOfAbsConv (embed (surplus a)) ≤ ((β+1:ℝ):EReal) := by
  obtain ⟨C,hc,hh⟩ := h
  rw [EReal.coe_add,EReal.coe_one]
  refine LSeries.abscissaOfAbsConv_le_of_isBigO_rpow (Asymptotics.isBigO_iff.mpr ⟨C,?_⟩)
  filter_upwards [hh] with n hn
  simp only [embed,surplus,norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ (0:ℝ)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact max_le hn (by positivity)

theorem no_zero_of_cap (hd : d ≠ 2) (hcop : q.Coprime d) (hb : 1/2 ≤ β)
    (h : Cap (volume d q) β)
    (ht : ∀ x : ℝ, β < x → twistFree d q x)
    {s : ℂ} (hs : β < s.re) (hu : twistFree d q s) (hs₁ : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  let a := volume d q
  let b := surplus a - a
  have he : embed a = embed (surplus a) - embed b := by ext n; simp [embed,b]
  have hp : 0 ≤ embed b := by
    intro n
    have hle : a n ≤ surplus a n := le_max_left _ _
    exact nonneg_iff.mpr ⟨by simpa only [embed,b,Pi.sub_apply,ofReal_re] using sub_nonneg.mpr hle,
      by simp [embed]⟩
  have hh : Moderate 1 b := by
    have hh' : Moderate 1 a := (slope_small d q (offset d q)).next
    obtain ⟨C,hc,hr⟩ := hh'
    refine ⟨C,hc,?_⟩
    intro n hn
    refine le_trans (b := |a n|) ?_ (hr n hn)
    simp only [b,Pi.sub_apply,surplus]
    rcases le_total (a n) 0 with hn'|hn'
    · simp [max_eq_right hn']
    · simp [max_eq_left hn']
  have hplus := cap_convergence h
  have hv := negative_part hd hcop he hp hb hplus (hh.abscissa.trans_lt (EReal.coe_lt_top _)) ht
  have htr := no_zero_inside hd hcop he hb hplus hv hs hu (1 : DirichletCharacter ℂ q)
  intro hz
  apply htr
  rw [entL,if_pos rfl,LFunctionTrivChar₁,Function.update_of_ne hs₁,
    LFunctionTrivChar_eq_mul_riemannZeta hs₁,hz,mul_zero,mul_zero]

#print axioms no_zero_of_cap

end
end AegisOmega.DiscreteZL.Lift

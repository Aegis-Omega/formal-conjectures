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
Copy of FormalConjecturesUtil/AegisQ20/AegisDiscreteV1.lean (sha256
ba4196f846a5ec0b7566c960bc04d853401c37be3b751e3dca7baefe8b6b84a3)
for the Landau end over the ZL definitions (HANDOFF §5 Q18).
Changes, made by a script: namespace AegisOmega.Discrete renamed AegisOmega.DiscreteZL;
no `module` keyword, plain imports;
No other line of a proof changed.
-/


import Mathlib


set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Discrete summation with exact correction at one

The inputs are the ordinary AEGIS prefix and a signed sequence. The proof
works with Dirichlet series at consecutive arguments. It uses no assumptions
on the distribution of primes or on zeros.
-/

namespace AegisOmega.DiscreteZL
noncomputable section
open Finset
def pref (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Ioc 0 n, f i

lemma prefix_zero (f : ℕ → ℝ) : pref f 0 = 0 := by simp [pref]

lemma prefix_succ (f : ℕ → ℝ) (n : ℕ) : pref f (n+1) = pref f n + f (n+1) := by
  rw [pref,sum_Ioc_succ_top (Nat.zero_le n),pref]

lemma prefix_sub {d n : ℕ} (h : d ≤ n) (f : ℕ → ℝ) :
    pref f n - pref f d = ∑ i ∈ Ioc d n, f i := by
  rw [sub_eq_iff_eq_add',pref,pref,← Ioc_union_Ioc_eq_Ioc (Nat.zero_le d) h,sum_union]
  rw [disjoint_left]
  exact fun i hi hj => (mem_Ioc.mp hj).1.not_ge (mem_Ioc.mp hi).2

end
end AegisOmega.DiscreteZL

/-! A second-order version of the AEGIS lemma `MbrResidualAnalytic.cpow_step_norm_le`.
The bound is uniform over a compact vertical set. It is the estimate
that lets one integrate a Dirichlet series one additional time. -/
namespace AegisOmega.DiscreteZL
open Complex Filter
open scoped Topology
noncomputable section

lemma cpow_short {a x σ M : ℝ} {z : ℂ} (ha : 1 ≤ a) (hx : a ≤ x) (hx' : x ≤ a+1)
    (hσ : 0 < σ) (hz : σ ≤ z.re) (hM : ‖z‖ ≤ M) :
    ‖(x:ℂ)^(-z) - (a:ℂ)^(-z)‖ ≤ M * a^(-σ-1) := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hm := (norm_nonneg z).trans hM
  have hz0 : z ≠ 0 := by intro e; rw [e,zero_re] at hz; linarith
  have hd (y : ℝ) (hy : y ∈ Set.Icc a x) :
      HasDerivWithinAt (fun t : ℝ => (t:ℂ)^(-z)) ((-z)*(y:ℂ)^(-z-1)) (Set.Icc a x) y :=
    (hasDerivAt_ofReal_cpow_const (ha'.trans_le hy.1).ne' (neg_ne_zero.mpr hz0)).hasDerivWithinAt
  have hb (y : ℝ) (hy : y ∈ Set.Ico a x) : ‖-z*(y:ℂ)^(-z-1)‖ ≤ M*a^(-σ-1) := by
    have hy0 := ha'.trans_le hy.1
    rw [norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos (ha'.trans_le hy.1),sub_re,neg_re,one_re]
    exact mul_le_mul hM ((Real.rpow_le_rpow_of_exponent_le (ha.trans hy.1)
      (show -z.re-1 ≤ -σ-1 by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos ha' hy.1 (by linarith))) (by positivity) hm
  exact (norm_image_sub_le_of_norm_deriv_le_segment' hd hb x ⟨hx,le_rfl⟩).trans
    (mul_le_of_le_one_right (by positivity) (by linarith))

def remTerm (n : ℕ) (z : ℂ) :=
  (n:ℂ)^(-z) - ((n+1:ℕ):ℂ)^(-z) - z*(n:ℂ)^(-(z+1))

theorem rem_bound {n : ℕ} (hn : 0 < n) {σ M : ℝ} {z : ℂ}
    (hσ : 0 < σ) (hz : σ ≤ z.re) (hM : ‖z‖ ≤ M) :
    ‖remTerm n z‖ ≤ M*(M+1) * (n:ℝ)^(-σ-2) := by
  let a : ℝ := n
  have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast hn
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hm := (norm_nonneg z).trans hM
  have hz0 : z ≠ 0 := by intro e; rw [e,zero_re] at hz; linarith
  let c := z*(a:ℂ)^(-z-1)
  let F := fun x : ℝ => (x:ℂ)^(-z) + (x:ℂ)*c
  have hd (x : ℝ) (hx : x ∈ Set.Icc a (a+1)) :
      HasDerivWithinAt F ((-z)*(x:ℂ)^(-z-1) + c) (Set.Icc a (a+1)) x := by
    have hlin : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
    have hcp := hasDerivAt_ofReal_cpow_const (ha'.trans_le hx.1).ne' (neg_ne_zero.mpr hz0)
    simpa only [one_mul,F] using! (hcp.add (hlin.mul_const c)).hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Set.Ico a (a+1)) :
      ‖(-z)*(x:ℂ)^(-z-1) + c‖ ≤ M*(M+1) * a^(-σ-2) := by
    have h := cpow_short (σ := σ+1) ha hx.1 hx.2.le (by positivity)
      (z := z+1) (by rw [add_re,one_re]; linarith)
      (M := M+1) ((norm_add_le ..).trans (by rw [norm_one]; linarith))
    rw [show (-z)*(x:ℂ)^(-z-1) + c = (-z)*((x:ℂ)^(-(z+1)) - (a:ℂ)^(-(z+1))) by
      unfold c; rw [show -(z+1) = -z-1 by ring]; ring,
      norm_mul,norm_neg,mul_assoc,show -σ-2=-(σ+1)-1 by ring]
    exact mul_le_mul hM h (norm_nonneg _) hm
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (a+1) ⟨by linarith,le_rfl⟩
  rw [show a+1-a=1 by ring,mul_one,norm_sub_rev] at hh
  have he : F a - F (a+1) = remTerm n z := by
    unfold F c a remTerm
    push_cast
    rw [show -(z+1)=-z-1 by ring]; ring
  rwa [he] at hh

lemma rem_diff {n : ℕ} (hn : 0 < n) : Differentiable ℂ (remTerm n) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn'' : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  exact ((differentiable_id.neg.const_cpow (Or.inl hn')).sub
    (differentiable_id.neg.const_cpow (Or.inl hn''))).sub
    (differentiable_id.mul ((differentiable_id.add_const (1:ℂ)).neg.const_cpow (Or.inl hn')))

end
end AegisOmega.DiscreteZL

/-! The difference between consecutive Dirichlet transforms is
holomorphic to the right of 1/2, independently of any RH-strength bound. -/
namespace AegisOmega.DiscreteZL
open Complex Finset Filter
open scoped Topology
noncomputable section

def embed (a : ℕ → ℝ) (n : ℕ) : ℂ := a n

def Moderate (l : ℕ) (a : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → |a n| ≤ C * (n:ℝ)^((l:ℝ)+1/4)

variable {l : ℕ} {a : ℕ → ℝ}

lemma Moderate.next (h : Moderate l a) : Moderate (l+1) (pref a) := by
  obtain ⟨C,hc,hh⟩ := h
  refine ⟨C,hc,?_⟩
  intro n hn
  unfold pref
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ Ioc 0 n, C*(n:ℝ)^((l:ℝ)+1/4) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
      exact (hh i h₁).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by positivity) (Nat.cast_le.mpr h₂) (by positivity)) hc)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,Nat.cast_add,Nat.cast_one,
        show (l:ℝ)+1+1/4=(l:ℝ)+1/4+1 by ring,
        Real.rpow_add (by positivity : 0 < (n:ℝ)) ((l:ℝ)+1/4) 1,Real.rpow_one]
      ring

lemma Moderate.abscissa (h : Moderate l a) :
    LSeries.abscissaOfAbsConv (embed a) ≤ ((l:ℝ) + 1/4 + 1 : ℝ) := by
  obtain ⟨C,hc,hh⟩ := h
  rw [EReal.coe_add _ 1,EReal.coe_one]
  refine LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨C,?_⟩
  intro n hn
  rw [embed,Complex.norm_real,Real.norm_eq_abs]
  exact hh n (Nat.pos_of_ne_zero hn)

lemma Moderate.sum (h : Moderate l a) {s : ℂ} (hs : (l:ℝ)+1/4+1 < s.re) :
    LSeriesSummable (embed a) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (h.abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr hs))

def etaDomain := {z : ℂ | (1:ℝ)/2 < z.re}

lemma eta_open : IsOpen etaDomain := isOpen_lt continuous_const continuous_re

def piece (l : ℕ) (a : ℕ → ℝ) (n : ℕ) (s : ℂ) :=
  if n = 0 then (0:ℂ) else embed a n * remTerm n (s+l)

def remainder (l : ℕ) (a : ℕ → ℝ) (s : ℂ) := ∑' n : ℕ, piece l a n s

lemma piece_diff (l : ℕ) (a : ℕ → ℝ) (n : ℕ) : Differentiable ℂ (piece l a n) := by
  by_cases hn : n = 0
  · simp only [funext (piece.eq_def l a n),if_pos hn]; exact differentiable_const _
  simp only [funext (piece.eq_def l a n),if_neg hn]
  exact (differentiable_const _).mul
    ((rem_diff (Nat.pos_of_ne_zero hn)).comp (differentiable_id.add_const (l:ℂ)))

lemma piece_bound (h : Moderate (l+1) a) {M : ℝ} (hm : 0 ≤ M) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n s, s ∈ etaDomain → ‖s‖ ≤ M → ‖piece l a n s‖ ≤ u n := by
  obtain ⟨C,hc,hh⟩ := h
  let K := M+(l:ℝ)
  have hk : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨_,(Real.summable_nat_rpow.mpr (by norm_num : -(5:ℝ)/4 < -1)).mul_left (C*(K*(K+1))),?_⟩
  intro n s hs hM
  by_cases hn : n = 0
  · rw [piece,if_pos hn,norm_zero]; positivity
  have hp : 0 < n := Nat.pos_of_ne_zero hn
  have hs' : (1:ℝ)/2+(l:ℝ) ≤ (s+l).re := by
    change 1/2 < s.re at hs
    simp only [add_re,natCast_re]; linarith
  have hK : ‖s+l‖ ≤ K :=
    (norm_add_le ..).trans (add_le_add hM (le_of_eq (Complex.norm_natCast _)))
  rw [piece,if_neg hn,norm_mul,embed,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (hh n hp) (rem_bound hp (by positivity) hs' hK) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity)]
  congr 2
  push_cast; ring

theorem remainder_diff (h : Moderate (l+1) a) :
    DifferentiableOn ℂ (remainder l a) etaDomain := by
  intro z hz
  let M := ‖z‖+1
  let U := etaDomain ∩ {w : ℂ | ‖w‖ < M}
  have hu : IsOpen U := eta_open.inter (isOpen_lt continuous_norm continuous_const)
  have hzu : z ∈ U := ⟨hz,show ‖z‖ < ‖z‖ + 1 by linarith⟩
  obtain ⟨u,hs,hb⟩ := piece_bound h (show 0 ≤ M by dsimp [M]; positivity)
  have hd : DifferentiableOn ℂ (remainder l a) U :=
    Complex.differentiableOn_tsum_of_summable_norm hs
      (fun n => (piece_diff l a n).differentiableOn) hu (fun n _ hw => hb n _ hw.1 hw.2.le)
  exact ((hd z hzu).differentiableAt (hu.mem_nhds hzu)).differentiableWithinAt

lemma piece_sum (h : Moderate (l+1) a) {z : ℂ} (hz : z ∈ etaDomain) :
    Summable fun n => piece l a n z := by
  obtain ⟨u,hs,hb⟩ := piece_bound h (norm_nonneg z)
  exact summable_norm_iff.mp (hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => hb n z hz le_rfl))

end
end AegisOmega.DiscreteZL

namespace AegisOmega.DiscreteZL
noncomputable section
open Complex
theorem step {a : ℕ → ℝ} {l : ℕ} (h : Moderate l a) (h₀ : a 0 = 0)
    {s : ℂ} (hs : 4 < s.re) :
    LSeries (embed a) (s+l) =
    (s+l)*LSeries (embed (pref a)) (s+l+1) + remainder l (pref a) s := by
  let b := pref a
  let u : ℂ := s+l
  have hd : s ∈ etaDomain := by change 1/2 < s.re; linarith
  have ha : Summable (LSeries.term (embed a) u) := h.sum (by simp [u]; linarith)
  have hb : Summable (LSeries.term (embed b) u) := h.next.sum (by simp [u]; linarith)
  have hb' : Summable (LSeries.term (embed b) (u+1)) := h.next.sum (by simp [u]; linarith)
  let v := fun n => LSeries.term (embed b) u n - LSeries.term (embed a) u n
  have hv : Summable v := hb.sub ha
  have hv' : Summable (fun n => v (n+1)) := (summable_nat_add_iff 1).mpr hv
  have hterm (n : ℕ) : LSeries.term (embed b) u n - v (n+1) =
      u * LSeries.term (embed b) (u+1) n + piece l b n s := by
    have h₁ : embed a 0 = 0 := by simp [embed,h₀]
    have h₂ : embed b 0 = 0 := by simp [embed,b,prefix_zero]
    have hsuc : embed b (n+1) = embed b n + embed a (n+1) := by
      simp only [embed,b,prefix_succ,ofReal_add]
    simp only [v,LSeries.term_def₀ h₁,LSeries.term_def₀ h₂,hsuc]
    by_cases hn : n = 0
    · simp [piece,hn,h₂]
    rw [piece,if_neg hn,remTerm]
    dsimp [u]; ring
  have he : (∑' n, (LSeries.term (embed b) u n - v (n+1))) =
      ∑' n, (u * LSeries.term (embed b) (u+1) n + piece l b n s) := tsum_congr hterm
  rw [hb.tsum_sub hv',(hb'.mul_left u).tsum_add (piece_sum h.next hd),tsum_mul_left] at he
  have hz : v 0 = 0 := by simp [v,LSeries.term_def]
  have hvsum := hv.tsum_eq_zero_add
  rw [hz,zero_add] at hvsum
  rw [← hvsum,show (∑' n, v n) = _ from hb.tsum_sub ha,sub_sub_cancel] at he
  exact he

end
end AegisOmega.DiscreteZL

/-! A discrete (1/n - 1/x) Riesz mean. Retain the slope and
its constant term separately. This avoids any Laplace integral or
sampling of real inputs. Source for the weight: the prime sums in
Alpöge's finite theta-lift comparison. -/

namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

def harmonicMass (a : ℕ → ℝ) := pref (fun n => a n / n)

def slope (a : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else harmonicMass a n - c

def area (a : ℕ → ℝ) (c : ℝ) := pref (slope a c)

lemma slope_zero (a : ℕ → ℝ) (c : ℝ) : slope a c 0 = 0 := if_pos rfl

lemma area_formula (a : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    area a c n = (n+1:ℝ) * harmonicMass a n - pref a n - n*c := by
  induction n with
  | zero => simp [area,harmonicMass,prefix_zero]
  | succ n ih =>
    have hh : harmonicMass a (n+1) = harmonicMass a n + a (n+1)/↑(n+1:ℕ) := prefix_succ _ _
    rw [area,prefix_succ,← area,ih,slope,if_neg (by omega),hh,prefix_succ]
    push_cast
    field_simp
    ring

lemma mass_area (a : ℕ → ℝ) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    pref a n = n * slope a c n + slope a c n + c - area a c n := by
  rw [slope,if_neg hn,area_formula]
  ring

open Complex

lemma sum_mass {a : ℕ → ℝ} {c : ℝ}
    (hg : Moderate 0 (slope a c)) {s : ℂ} (hs : 4 < s.re) :
    LSeries (embed (pref a)) (s+1) =
      LSeries (embed (slope a c)) s + LSeries (embed (slope a c)) (s+1) +
        (c:ℂ)*LSeries (fun _ => (1:ℂ)) (s+1) - LSeries (embed (area a c)) (s+1) := by
  have h₁ := hg.sum (s:=s) (by push_cast; linarith)
  have h₂ := hg.sum (s:=s+1) (by simp; linarith)
  have h₃ : LSeriesSummable (fun _ => (1:ℂ)) (s+1) := by
    exact LSeriesSummable_one_iff.mpr (by simp; linarith)
  have h₄ := hg.next.sum (s:=s+1) (by simp; linarith)
  have eq : LSeries.term (embed (pref a)) (s+1) =
      fun n => LSeries.term (embed (slope a c)) s n +
        LSeries.term (embed (slope a c)) (s+1) n +
        (c:ℂ)* LSeries.term (fun _ => (1:ℂ)) (s+1) n -
        LSeries.term (embed (area a c)) (s+1) n := by
    ext1 n
    by_cases hn : n = 0
    · simp [hn,LSeries.term_def]
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [LSeries.term_def,if_neg hn,embed,mass_area a c hn,ofReal_add,ofReal_sub,
      ofReal_mul,ofReal_natCast,Complex.cpow_add _ _ hn',Complex.cpow_one]
    have hp : (n:ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn')
    field_simp
  change Summable _ at h₁ h₂ h₃ h₄
  change Summable (LSeries.term (embed (area a c)) (s+1)) at h₄
  unfold LSeries
  rw [eq]
  dsimp only
  rw [((h₁.add h₂).add (h₃.mul_left _)).tsum_sub h₄,
    (h₁.add h₂).tsum_add (h₃.mul_left _),h₁.tsum_add h₂,tsum_mul_left]

def correction (a : ℕ → ℝ) (c : ℝ) (s : ℂ) :=
  s * (remainder 0 (area a c) s + LSeries (embed (slope a c)) (s+1) +
    (c:ℂ)*LSeries (fun _ => (1:ℂ)) (s+1)) + remainder 0 (pref a) s

theorem tilt {a : ℕ → ℝ} {c : ℝ} (ha : Moderate 0 a) (hz : a 0 = 0)
    (hg : Moderate 0 (slope a c)) {s : ℂ} (hs : 4 < s.re) :
    LSeries (embed a) s = s * (s - 1) * LSeries (embed (area a c)) (s+1) +
      correction a c s := by
  have u := step ha hz hs
  have v := step hg (slope_zero ..) hs
  simp only [Nat.cast_zero,add_zero] at u v
  rw [u,sum_mass hg hs,v]
  unfold correction area
  ring

#print axioms tilt

end
end AegisOmega.DiscreteZL.Lift

/-! Pointwise normalization at the pole. The error at one is *exactly*
the centering constant. This saves a separate hypothesis on a summatory
function at the edge of convergence. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

open Complex Topology

lemma correction_diff {a : ℕ → ℝ} {c : ℝ} (ha : Moderate 0 a)
    (hg : Moderate 0 (slope a c)) :
    DifferentiableOn ℂ (correction a c) etaDomain := by
  have h₁ : DifferentiableOn ℂ (fun s => LSeries (embed (slope a c)) (s+1)) etaDomain := by
    apply (LSeries_differentiableOn _).comp (differentiable_id.add_const 1).differentiableOn
    intro z hz
    change 1/2 < z.re at hz
    exact hg.abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr (by simp; linarith))
  have h₂ : DifferentiableOn ℂ (fun s => LSeries (fun _ => (1:ℂ)) (s+1)) etaDomain := by
    apply (LSeries_differentiableOn _).comp (differentiable_id.add_const 1).differentiableOn
    intro z hz
    change 1/2 < z.re at hz
    have h : LSeriesSummable (fun _ => (1:ℂ)) (5/4) :=
      LSeriesSummable_one_iff.mpr (by norm_num)
    exact h.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by simp; linarith))
  exact (differentiableOn_id.mul (((remainder_diff hg.next).add h₁).add
    (differentiableOn_const _ |>.mul h₂))).add (remainder_diff ha.next)

def endpoint (c : ℝ) (n : ℕ) : ℂ := if n = 0 then c else c / (n:ℂ)

lemma corrected_piece (a : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    piece 0 (area a c) n 1 + LSeries.term (embed (slope a c)) (1+1) n +
      (c:ℂ)*LSeries.term (fun _ => (1:ℂ)) (1+1) n + piece 0 (pref a) n 1 =
      endpoint c n - endpoint c (n+1) := by
  by_cases hn : n = 0
  · simp [piece,LSeries.term_def,endpoint,hn]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [piece,remTerm,LSeries.term_def,endpoint,if_neg hn,if_neg (Nat.succ_ne_zero n),
    embed,mass_area a c hn,ofReal_add,ofReal_sub,ofReal_mul,ofReal_natCast,Nat.cast_zero,add_zero,
    cpow_neg,Complex.cpow_add _ _ hn',Complex.cpow_one,Nat.cast_succ]
  field_simp
  ring

theorem correction_one {a : ℕ → ℝ} {c : ℝ} (ha : Moderate 0 a)
    (hg : Moderate 0 (slope a c)) : correction a c 1 = c := by
  have he : (1:ℂ) ∈ etaDomain := by norm_num [etaDomain]
  have hg' : Summable (fun n => piece 0 (area a c) n 1) := piece_sum hg.next he
  have hp : Summable (LSeries.term (embed (slope a c)) (1+1)) := hg.sum (by norm_num)
  have hz : Summable (LSeries.term (fun _ => (1:ℂ)) (1+1)) :=
    LSeriesSummable_one_iff.mpr (by norm_num)
  have hh := (((hg'.hasSum.add hp.hasSum).add (hz.hasSum.mul_left (c:ℂ))).add
    (piece_sum ha.next he).hasSum).tendsto_sum_nat
  have heq (n : ℕ) : (∑ i ∈ range n, (piece 0 (area a c) i 1 +
      LSeries.term (embed (slope a c)) (1+1) i + (c:ℂ)*LSeries.term (fun _ => (1:ℂ)) (1+1) i +
      piece 0 (pref a) i 1)) = (c:ℂ) - endpoint c n := by
    simp only [corrected_piece,sum_range_sub',show endpoint c 0 = c by simp [endpoint]]
  have he₀ : Tendsto (endpoint c) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (c:ℂ)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [endpoint,hn.ne',div_eq_mul_inv]
  have he₁ := he₀.const_sub (c:ℂ)
  rw [sub_zero] at he₁
  rw [correction,one_mul]
  exact tendsto_nhds_unique hh (he₁.congr' (Eventually.of_forall (fun n => (heq n).symm)))

#print axioms correction_one

end
end AegisOmega.DiscreteZL.Lift

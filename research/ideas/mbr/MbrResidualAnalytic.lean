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

import MbrCenteredMellin
namespace VortexIdeas.MbrCentered
open Finset Filter
open scoped Topology
open VortexIdeas.MbrChebyshev (ψ)

/-- Direct residual criterion, with no PNT or sublinearity premise. -/
theorem residual_mellin_summable (a C σ : ℝ)
    (ha : (1:ℝ)/2 < a) (hC : 0 ≤ C) (hσ : a-1/2 < σ)
    (hR : ∀ Y : ℕ, 0 < Y → rootVar Y (dyadicResidual ψ) ≤ C*(Y : ℝ)^a) :
    Summable (mellinTerm (dyadicResidual ψ) σ) := by
  let f := dyadicResidual ψ
  let B := Real.sqrt (C^2+(meanBaseConstant f a C)^2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply summable_mellinTerm_of_dyadic_energy f a B σ ha hB hσ
  intro j
  have h := dyadic_energy_power f a C ha hC hR j
  dsimp [B]
  rw [Real.sq_sqrt (by positivity)]
  exact h

theorem cpow_step_norm_le (n : ℕ) (hn : 0 < n) (σ M : ℝ) (z : ℂ)
    (hσ : 0 < σ) (hz : σ ≤ z.re) (hM : ‖z‖ ≤ M) :
    ‖((n : ℂ)^(-z)) - ((↑(n+1 : ℕ) : ℂ)^(-z))‖ ≤
      M*(n : ℝ)^(-σ-1) := by
  let a : ℝ := n
  let b : ℝ := a+1
  let F : ℝ → ℂ := fun x => (x : ℂ)^(-z)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hn
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simp at hz
    linarith
  have hder (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivWithinAt F ((-z)*(x : ℂ)^(-z-1)) (Set.Icc a b) x := by
    have hx0 : 0 < x := ha.trans_le hx.1
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt hx0) (neg_ne_zero.mpr hz0)).hasDerivWithinAt
  have hbound (x : ℝ) (hx : x ∈ Set.Ico a b) :
      ‖(-z)*(x : ℂ)^(-z-1)‖ ≤ M*a^(-σ-1) := by
    have hx0 : 0 < x := ha.trans_le hx.1
    have hxa : 1 ≤ x := by
      have h1 : (1:ℝ) ≤ a := by dsimp [a]; exact_mod_cast (show 1 ≤ n by omega)
      exact h1.trans hx.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    have h1 := Real.rpow_le_rpow_of_exponent_le hxa (show -z.re-1 ≤ -σ-1 by linarith)
    have h2 := Real.rpow_le_rpow_of_nonpos ha hx.1 (show -σ-1 ≤ 0 by linarith)
    exact mul_le_mul hM (h1.trans h2) (by positivity) (norm_nonneg z |>.trans hM)
  have hb : b ∈ Set.Icc a b := ⟨by dsimp [b]; linarith, le_rfl⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound b hb
  have hba : b-a = 1 := by dsimp [b]; ring
  rw [hba,mul_one] at h
  change ‖((b : ℂ)^(-z)) - ((a : ℂ)^(-z))‖ ≤ _ at h
  rw [norm_sub_rev] at h
  simpa [a,b,Nat.cast_add,Nat.cast_one] using h

noncomputable def abelTerm (f : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  if 2 ≤ n then (f n : ℂ)*((n : ℂ)^(-z) - (↑(n+1 : ℕ) : ℂ)^(-z)) else 0

noncomputable def abelTransform (f : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, abelTerm f n z

theorem abelTerm_norm_le (f : ℕ → ℝ) (n : ℕ) (σ M : ℝ) (z : ℂ)
    (hσ : 0 < σ) (hz : σ ≤ z.re) (hM : ‖z‖ ≤ M) :
    ‖abelTerm f n z‖ ≤ M*mellinTerm f σ n := by
  unfold abelTerm mellinTerm
  split_ifs with hn
  · rw [norm_mul, Complex.norm_real]
    calc
      _ ≤ |f n| * (M*(n : ℝ)^(-σ-1)) := mul_le_mul_of_nonneg_left
        (cpow_step_norm_le n (by omega) σ M z hσ hz hM) (abs_nonneg _)
      _ = _ := by ring
  · simp

theorem abelTerm_differentiable (f : ℕ → ℝ) (n : ℕ) :
    Differentiable ℂ (abelTerm f n) := by
  by_cases hn : 2 ≤ n
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn10 : (↑(n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
    have h1 : Differentiable ℂ (fun z : ℂ => (n : ℂ)^(-z)) :=
      differentiable_id.neg.const_cpow (Or.inl hn0)
    have h2 : Differentiable ℂ (fun z : ℂ => (↑(n+1 : ℕ) : ℂ)^(-z)) :=
      differentiable_id.neg.const_cpow (Or.inl hn10)
    have he : abelTerm f n = (fun z : ℂ => (f n : ℂ)*((n : ℂ)^(-z)-(↑(n+1 : ℕ) : ℂ)^(-z))) := by
      funext z
      exact if_pos hn
    rw [he]
    exact (differentiable_const (f n : ℂ)).mul (h1.sub h2)
  · have he : abelTerm f n = (fun _ : ℂ => (0 : ℂ)) := by
      funext z
      exact if_neg hn
    rw [he]
    exact differentiable_const 0

theorem abelTransform_differentiableOn (f : ℕ → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hs : Summable (mellinTerm f σ)) :
    DifferentiableOn ℂ (abelTransform f) {z : ℂ | σ < z.re} := by
  intro z hz
  let M : ℝ := ‖z‖+1
  let U : Set ℂ := {w : ℂ | σ < w.re ∧ ‖w‖ < M}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨hz,by dsimp [M]; linarith⟩
  have hdiff : DifferentiableOn ℂ (abelTransform f) U := by
    unfold abelTransform
    apply Complex.differentiableOn_tsum_of_summable_norm (hs.mul_left M)
      (fun i => (abelTerm_differentiable f i).differentiableOn) hU
    intro i w hw
    exact abelTerm_norm_le f i σ M w hσ hw.1.le hw.2.le
  exact (hdiff z hzU).differentiableAt (hU.mem_nhds hzU) |>.differentiableWithinAt

theorem residual_abel_holomorphic (a C σ : ℝ)
    (ha : (1:ℝ)/2 < a) (hC : 0 ≤ C) (hσ : a-1/2 < σ)
    (hR : ∀ Y : ℕ, 0 < Y → rootVar Y (dyadicResidual ψ) ≤ C*(Y : ℝ)^a) :
    DifferentiableOn ℂ (abelTransform (dyadicResidual ψ)) {z : ℂ | σ < z.re} :=
  abelTransform_differentiableOn _ σ (by linarith) (residual_mellin_summable a C σ ha hC hσ hR)

#print axioms residual_mellin_summable
#print axioms cpow_step_norm_le
#print axioms abelTerm_norm_le
#print axioms abelTerm_differentiable
#print axioms abelTransform_differentiableOn
#print axioms residual_abel_holomorphic
end VortexIdeas.MbrCentered

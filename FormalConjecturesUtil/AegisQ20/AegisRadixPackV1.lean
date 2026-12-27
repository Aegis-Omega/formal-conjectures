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

/- AEGIS Q20, local arithmetic extension over 08fddd4a. Geometric inputs
via the formalization by Anthropic PBC of Alpöge et al., 72fead10. -/
module

public import FormalConjecturesUtil.AegisQ20.AegisFibrePlacesV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! Round the full alphabet to an integer. The volume cost of rounding
is at most e over the entire block, even when the dimension grows. -/
namespace AegisOmega.Radix
open Real Filter New
noncomputable section

lemma round_block {n : ℕ} {U : ℝ} (hn : 0 < n) (h : (n:ℝ) ≤ U) :
    ∃ H : ℕ, 0 < H ∧ (H:ℝ)^n ≤ U^n ∧ U^n ≤ exp 1 * (H:ℝ)^n := by
  let H := ⌊U⌋₊
  have hU : 0 ≤ U := (Nat.cast_nonneg _).trans h
  have hH : (0:ℝ) < H := by exact_mod_cast hn.trans_le (Nat.le_floor h)
  have hNH : (n:ℝ) ≤ H := by exact_mod_cast Nat.le_floor h
  refine ⟨H, by exact_mod_cast hH, pow_le_pow_left₀ hH.le (Nat.floor_le hU) _, ?_⟩
  have hi : U ≤ exp (1/H) * H := by
    calc
      U ≤ (H:ℝ)+1 := (Nat.lt_floor_add_one U).le
      _ = (1/(H:ℝ)+1)*H := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hH.le
  have hc : (n:ℝ) * (1/H) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one hH).mpr hNH
  refine (pow_le_pow_left₀ hU hi n).trans ?_
  rw [mul_pow,← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hc) (by positivity)

/-- Input D bounds the coefficient l₀ s in the original (unrestricted) problem.
The width of the short quotient is u. -/
theorem fit_block {n u : ℕ} {D F : ℝ} (hn : 0 < n) (hD : 0 < D)
    (hm : (n:ℝ)^n * D^n ≤ (2:ℝ)^u)
    (hf : (2:ℝ)^u ≤ D^n * F) :
    ∃ H : ℕ, 0 < H ∧ ((H:ℝ)*D)^n ≤ (2:ℝ)^u ∧
      (2:ℝ)^u ≤ exp 1 * (H:ℝ)^n * D^n ∧ (H:ℝ)^n ≤ F := by
  let U := exp (log ((2:ℝ)^u / D^n) / n)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hU : U^n * D^n = (2:ℝ)^u := by
    unfold U
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hn'.ne',Real.exp_log (by positivity),
      div_mul_cancel₀ _ (by positivity)]
  have hu : (n:ℝ) ≤ U := by
    apply le_of_pow_le_pow_left₀ hn.ne' (exp_pos _).le
    exact le_of_mul_le_mul_right (hm.trans_eq hU.symm) (pow_pos hD n)
  obtain ⟨H,hp,hl,hh⟩ := round_block hn hu
  have ho := (mul_le_mul_of_nonneg_right hl (pow_pos hD n).le).trans_eq hU
  refine ⟨H,hp,by rw [mul_pow]; exact ho,hU.symm.trans_le
    (mul_le_mul_of_nonneg_right hh (pow_pos hD n).le),?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos hD n)
  exact ho.trans (hf.trans_eq (mul_comm _ _))

#print axioms round_block
#print axioms fit_block
end
end AegisOmega.Radix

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

import AveragedTranslationV1
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lemma R, step R3: the archimedean energy under a contraction

In log coordinates the archimedean part of the Weil form of `G` is
`archE G = ∫_{w > 0} κ w · defect G w`, `κ w = e^{-w/2} / (1 - e^{-2w}) = e^{w/2} / (2 sinh w)`.
For the contraction `G_s v = G (v / s)`, `1/2 ≤ s ≤ 1`:

* `defect_dil`: `defect G_s u = s · defect G (u / s)`;
* `archE_dil`: `archE G_s = s · ∫_{w>0} s κ(s w) · defect G w`;
* `kernel_diff_le`: `s κ(s w) - κ w ≤ (1 - s) · Bk w` with
  `Bk w = e^{-w/4} (w/2 + 1/2) + (1 + w)(1 + 2w) e^{-3w/2} / w`;
* `archE_dil_le`: `archE G_s - s · archE G ≤ s (1 - s) ∫_{w>0} Bk w · defect G w`.

The bound is one-sided, which is the direction the right-openness step uses, and needs only
`e^t ≥ 1 + t`. Near `0`, `Bk w ≈ 3/(2w)`, so the right side is `O(1 - s)` times the log-energy.
-/

open MeasureTheory Set Real

namespace AEGIS.ArchDilationV1

open AEGIS.AveragedTranslationV1

/-- `κ w = e^{-w/2} / (1 - e^{-2w})`. -/
noncomputable def κ (w : ℝ) : ℝ := exp (-(w / 2)) / (1 - exp (-(2 * w)))

/-- The comparison kernel. -/
noncomputable def Bk (w : ℝ) : ℝ :=
  exp (-(w / 4)) * (w / 2 + 1 / 2) + (1 + w) * (1 + 2 * w) * exp (-(3 * w / 2)) / w

/-- Archimedean energy in log coordinates. -/
noncomputable def archE (G : ℝ → ℂ) : ℝ := ∫ w in Ioi 0, κ w * defect G w

lemma one_sub_exp_neg_le (t : ℝ) : 1 - exp (-t) ≤ t := by
  linarith [add_one_le_exp (-t)]

lemma exp_neg_mul_le_one {t : ℝ} : exp (-t) * (1 + t) ≤ 1 := by
  have h := add_one_le_exp t
  have hp := exp_pos (-t)
  calc exp (-t) * (1 + t) ≤ exp (-t) * exp t := by
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
    _ = 1 := by rw [← exp_add]; simp

lemma div_le_one_sub_exp_neg {t : ℝ} (ht : 0 ≤ t) : t / (1 + t) ≤ 1 - exp (-t) := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [exp_neg_mul_le_one (t := t)]

lemma one_sub_exp_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - exp (-t) := by
  have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  linarith

/-- The kernel inequality. -/
theorem kernel_diff_le {s w : ℝ} (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1) (hw : 0 < w) :
    s * κ (s * w) - κ w ≤ (1 - s) * Bk w := by
  have hs0 : 0 < s := by linarith
  have hsw : 0 < s * w := mul_pos hs0 hw
  set a := exp (-(s * w / 2)) with ha_def
  set b := exp (-(w / 2)) with hb_def
  set A := 1 - exp (-(2 * (s * w))) with hA_def
  set B := 1 - exp (-(2 * w)) with hB_def
  have ha : 0 < a := exp_pos _
  have hb : 0 < b := exp_pos _
  have hA : 0 < A := one_sub_exp_pos (by positivity)
  have hB : 0 < B := one_sub_exp_pos (by positivity)
  have hκs : κ (s * w) = a / A := rfl
  have hκ : κ w = b / B := rfl
  -- `b = a · e^{-(1-s) w / 2}`
  have hba : b = a * exp (-((1 - s) * w / 2)) := by
    rw [ha_def, hb_def, ← exp_add]; congr 1; ring
  -- `a - b ≤ a (1 - s) w / 2`
  have hab : a - b ≤ a * ((1 - s) * w / 2) := by
    rw [hba]
    have := one_sub_exp_neg_le ((1 - s) * w / 2)
    nlinarith
  have hab0 : 0 ≤ a - b := by
    rw [hba]
    have : exp (-((1 - s) * w / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  -- `1 / A ≤ 1 + 1 / w`
  have hAlow : w / (1 + w) ≤ A := by
    have h1 := div_le_one_sub_exp_neg (t := 2 * (s * w)) (by positivity)
    have h2 : w / (1 + w) ≤ 2 * (s * w) / (1 + 2 * (s * w)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hBlow : 2 * w / (1 + 2 * w) ≤ B := div_le_one_sub_exp_neg (by positivity)
  have hinvA : 1 / A ≤ 1 + 1 / w := by
    rw [div_le_iff₀ hA]
    have : 1 ≤ (1 + 1 / w) * (w / (1 + w)) := by
      have e : (1 + 1 / w) * (w / (1 + w)) = 1 := by field_simp; ring_nf
      rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hAlow (by positivity : (0:ℝ) ≤ 1 + 1 / w)]
  -- `a ≤ e^{-w/4}`
  have ha4 : a ≤ exp (-(w / 4)) := exp_le_exp.mpr (by nlinarith)
  -- first term
  have hT1 : (a - b) / A ≤ (1 - s) * (exp (-(w / 4)) * (w / 2 + 1 / 2)) := by
    have e1 : (a - b) / A = (a - b) * (1 / A) := by ring
    rw [e1]
    have hw2 : (1 + 1 / w) * (w / 2) = w / 2 + 1 / 2 := by field_simp
    calc (a - b) * (1 / A) ≤ (a * ((1 - s) * w / 2)) * (1 + 1 / w) :=
          mul_le_mul hab hinvA (by positivity) (by nlinarith)
      _ = (1 - s) * (a * ((1 + 1 / w) * (w / 2))) := by ring
      _ = (1 - s) * (a * (w / 2 + 1 / 2)) := by rw [hw2]
      _ ≤ (1 - s) * (exp (-(w / 4)) * (w / 2 + 1 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right ha4 (by positivity)
  -- second term: `b (B - A) / (A B)`
  have hBA : B - A = exp (-(2 * (s * w))) * (1 - exp (-(2 * ((1 - s) * w)))) := by
    rw [hB_def, hA_def, mul_sub, mul_one, ← exp_add]
    have : -(2 * (s * w)) + -(2 * ((1 - s) * w)) = -(2 * w) := by ring
    rw [this]; ring
  have hBA_le : B - A ≤ exp (-w) * (2 * (1 - s) * w) := by
    rw [hBA]
    have h1 := one_sub_exp_neg_le (2 * ((1 - s) * w))
    have h2 : exp (-(2 * (s * w))) ≤ exp (-w) := exp_le_exp.mpr (by nlinarith)
    have h3 : 0 ≤ 1 - exp (-(2 * ((1 - s) * w))) := by
      have : exp (-(2 * ((1 - s) * w))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    calc exp (-(2 * (s * w))) * (1 - exp (-(2 * ((1 - s) * w))))
        ≤ exp (-w) * (2 * ((1 - s) * w)) :=
          mul_le_mul h2 h1 h3 (exp_pos _).le
      _ = exp (-w) * (2 * (1 - s) * w) := by ring
  have hAB : 2 * w ^ 2 / ((1 + w) * (1 + 2 * w)) ≤ A * B := by
    have := mul_le_mul hAlow hBlow (by positivity) hA.le
    calc 2 * w ^ 2 / ((1 + w) * (1 + 2 * w)) = w / (1 + w) * (2 * w / (1 + 2 * w)) := by
          field_simp
      _ ≤ A * B := this
  have hT2 : b * (B - A) / (A * B) ≤
      (1 - s) * ((1 + w) * (1 + 2 * w) * exp (-(3 * w / 2)) / w) := by
    have hpos : 0 < 2 * w ^ 2 / ((1 + w) * (1 + 2 * w)) := by positivity
    have hBA0 : 0 ≤ B - A := by
      rw [hBA]
      have : exp (-(2 * ((1 - s) * w))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have := exp_pos (-(2 * (s * w)))
      nlinarith
    calc b * (B - A) / (A * B) ≤ b * (B - A) / (2 * w ^ 2 / ((1 + w) * (1 + 2 * w))) :=
          div_le_div_of_nonneg_left (by positivity) hpos hAB
      _ ≤ b * (exp (-w) * (2 * (1 - s) * w)) / (2 * w ^ 2 / ((1 + w) * (1 + 2 * w))) := by
          apply div_le_div_of_nonneg_right _ hpos.le
          exact mul_le_mul_of_nonneg_left hBA_le hb.le
      _ = (1 - s) * ((1 + w) * (1 + 2 * w) * (b * exp (-w)) / w) := by
          field_simp
      _ = (1 - s) * ((1 + w) * (1 + 2 * w) * exp (-(3 * w / 2)) / w) := by
          rw [hb_def, ← exp_add]; congr 3; ring
  -- assemble
  have hsplit : κ (s * w) - κ w = (a - b) / A + b * (B - A) / (A * B) := by
    rw [hκs, hκ]; field_simp; ring
  have hκs0 : 0 ≤ κ (s * w) := by rw [hκs]; positivity
  have hle : s * κ (s * w) ≤ κ (s * w) := mul_le_of_le_one_left hκs0 hs1
  calc s * κ (s * w) - κ w ≤ κ (s * w) - κ w := by linarith
    _ = (a - b) / A + b * (B - A) / (A * B) := hsplit
    _ ≤ (1 - s) * (exp (-(w / 4)) * (w / 2 + 1 / 2)) +
        (1 - s) * ((1 + w) * (1 + 2 * w) * exp (-(3 * w / 2)) / w) := add_le_add hT1 hT2
    _ = (1 - s) * Bk w := by unfold Bk; ring

/-- Defect of a contraction. -/
theorem defect_dil (G : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    defect (fun v => G (v / s)) u = s * defect G (u / s) := by
  unfold defect
  have h : (fun v => ‖G ((v + u) / s) - G (v / s)‖ ^ 2) =
      fun v => (fun w => ‖G (w + u / s) - G w‖ ^ 2) (v / s) := by
    funext v; simp only [add_div]
  simp only [] at h ⊢
  rw [h, Measure.integral_comp_div (fun w => ‖G (w + u / s) - G w‖ ^ 2) s, smul_eq_mul,
    abs_of_pos hs]

/-- Archimedean energy of a contraction. -/
theorem archE_dil (G : ℝ → ℂ) {s : ℝ} (hs : 0 < s) :
    archE (fun v => G (v / s)) = s * ∫ w in Ioi 0, s * κ (s * w) * defect G w := by
  unfold archE
  simp_rw [defect_dil G hs]
  have h := integral_comp_mul_left_Ioi (fun y => κ (s * y) * (s * defect G y)) 0
    (inv_pos.mpr hs)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  have e : (fun x => κ (s * (s⁻¹ * x)) * (s * defect G (s⁻¹ * x))) =
      fun w => κ w * (s * defect G (w / s)) := by
    funext x
    rw [show s * (s⁻¹ * x) = x by field_simp, show s⁻¹ * x = x / s by ring]
  rw [e] at h
  rw [h]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only []
  ring

/-- R3: one-sided bound for the archimedean energy under a contraction. -/
theorem archE_dil_le (G : ℝ → ℂ) {s : ℝ} (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1)
    (h1 : IntegrableOn (fun w => κ w * defect G w) (Ioi 0))
    (h2 : IntegrableOn (fun w => s * κ (s * w) * defect G w) (Ioi 0))
    (h3 : IntegrableOn (fun w => Bk w * defect G w) (Ioi 0)) :
    archE (fun v => G (v / s)) - s * archE G ≤
      s * ((1 - s) * ∫ w in Ioi 0, Bk w * defect G w) := by
  have hs0 : 0 < s := by linarith
  rw [archE_dil G hs0, archE, ← mul_sub, ← integral_sub h2 h1]
  apply mul_le_mul_of_nonneg_left _ hs0.le
  rw [← integral_const_mul]
  refine setIntegral_mono_on (h2.sub h1) (h3.const_mul _) measurableSet_Ioi fun w hw => ?_
  have hk := kernel_diff_le hs hs1 hw
  have hd := defect_nonneg G w
  have := mul_le_mul_of_nonneg_right hk hd
  linarith

end AEGIS.ArchDilationV1

#print axioms AEGIS.ArchDilationV1.kernel_diff_le
#print axioms AEGIS.ArchDilationV1.defect_dil
#print axioms AEGIS.ArchDilationV1.archE_dil
#print axioms AEGIS.ArchDilationV1.archE_dil_le

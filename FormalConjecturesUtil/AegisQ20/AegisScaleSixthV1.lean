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
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisFrameV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Scaling the signed remainder with a sixth power of the long logarithm

Keep the extra factor Z explicit through the comparison of the two place
counts. At the last step take Z = exp (log L / 6). Bounding L by twice
the sample power then costs at most a factor of eight in the leading term.
-/

namespace AegisOmega.Discrete.Lift
open Real

lemma normalize_sixth {A B m x L φ R U V : ℝ} (Z : ℝ) (ha : 0 ≤ A) (hb : 0 < B) (hx : 0 < x)
    (hl : 0 ≤ L) (hZ : 0 ≤ Z) (hp : 0 ≤ φ) (hr : A ≤ B*L) (hm : √x ≤ m)
    (hU : x*U ≤ 1) (hV : -(x*V) ≤ 1)
    (h : m * (B*(R-U) + A*V) ≤ 275*(A*φ*(L*Z))) :
    x*R ≤ 275*φ*(L^2*Z)*√x + (1+L) := by
  have hm' := (sqrt_pos.mpr hx).trans_le hm
  have hk : x ≤ m*√x := by
    simpa [mul_self_sqrt hx.le] using mul_le_mul_of_nonneg_right hm (sqrt_nonneg x)
  have hcost : 275*(A*φ*(L*Z))*x ≤ 275*(B*L*φ*(L*Z))*(m*√x) := by
    gcongr
  apply le_of_mul_le_mul_left _ (mul_pos hm' hb)
  linarith only [mul_le_mul_of_nonneg_right h hx.le, hcost,
    mul_le_mul_of_nonneg_left hU (mul_pos hm' hb).le,
    mul_le_mul_of_nonneg_left hV (mul_nonneg hm'.le ha), mul_le_mul_of_nonneg_left hr hm'.le]

lemma scale_sixth {φ L x ε β : ℝ} (hp : 0 ≤ φ) (hl : 0 < L) (hx : 1 ≤ x)
    (he : 0 < ε) (hb : 1/2 + (13/6)*ε ≤ β) (h : L ≤ x^ε+1) :
    275*φ*(L^2*Real.exp (Real.log L / 6))*√x + (1+L) ≤ (2200*φ+3) * x^β := by
  have hx' := zero_lt_one.trans_le hx
  have h₁ := one_le_rpow hx he.le
  have h₂ : L ≤ 2 * x^ε := by linarith
  have hu : 1+L ≤ 3 * x^β := by
    linarith [rpow_le_rpow_of_exponent_le hx (show ε ≤ β by linarith)]
  have hZ : exp (log L / 6) ≤ 2 * x^(ε*(1/6:ℝ)) := by
    have htwo : (2:ℝ)^(1/6:ℝ) ≤ 2 := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/6:ℝ) ≤ 1)
    calc
      _ = L^(1/6:ℝ) := by rw [rpow_def_of_pos hl]; congr 1; ring
      _ ≤ (2 * x^ε)^(1/6:ℝ) := rpow_le_rpow hl.le h₂ (by norm_num)
      _ ≤ _ := by
        rw [mul_rpow (by norm_num) (by positivity), rpow_mul hx'.le]
        exact mul_le_mul_of_nonneg_right htwo (by positivity)
  have hv : L^2 * exp (log L / 6) * √x ≤ 8*x^β := by
    calc
      _ ≤ (2 * x^ε)^2 * (2 * x^(ε*(1/6:ℝ))) * √x := by gcongr
      _ = 8 * (x^ε * x^ε * x^(ε*(1/6:ℝ)) * x^(1/2:ℝ)) := by
        rw [sqrt_eq_rpow]
        ring
      _ ≤ _ := by
        rw [← Real.rpow_add hx', ← Real.rpow_add hx', ← Real.rpow_add hx']
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le hx (by linarith only [hb])) (by norm_num)
  linarith only [hu,mul_le_mul_of_nonneg_left hv hp]

#print axioms normalize_sixth
#print axioms scale_sixth
end AegisOmega.Discrete.Lift

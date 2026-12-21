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

import New.Spanning.Unfolding.FillingAdmissible

/-! Local test, not upstream. Threshold 9 for the second moment. The hypothesis `h_lower` is
verbatim the first conjunct of `mainSecondMoment_ratio_of_lower` (evidence/q19/second_moment,
SecondMomentLower.lean sha 7f721b29…ef6c, RC=0); that lemma is not recompiled here. -/

namespace New.Data
open Finset Real Filling Subgroup MulAction Fintype Shape NeZero NumberField
variable {P : Parameters} (D : Data P)

theorem mainSecondMoment_ratio_ge_nine_of_lower {δ : ℝ} (hδ' : δ ≤ 9 * D.logB / 8)
    (h_lower : -(D.f * D.k * D.logB / 4) - 2 * (D.f * D.k * δ) ≤
        log (D.filling.mainSecondMoment / D.filling.identitySecondMoment) -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f))) :
    D.b ^ (9 * (D.k * D.f)) ≤ D.filling.mainSecondMoment / D.filling.identitySecondMoment := by
  have M_pos : (0 : ℝ) < D.M := Nat.cast_pos.2 (pos D.M)
  have ratio_pos : 0 < D.filling.mainSecondMoment / D.filling.identitySecondMoment := by
    have order_pos : 0 < D.filling.unipotentOrder := by simp [← card_reducedImage_besselU]
    rw [mainSecondMoment_div_identitySecondMoment_eq]
    positivity [D.filling.besselDegree_pos, mass_pos D.E D.k, mass_pos D.E D.r, D.pow_sub_one_pos]
  have log_factor_nonneg :
      0 ≤ log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f) :=
    mod_cast log_natCast_nonneg (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f)
  have level_ge : (D.f * D.k : ℝ) * (19 * D.logB) ≤ D.f * D.k * log D.M := by
    gcongr
    simpa using log_le_log (by positivity) (D.le_of_hasLogBound : D.b ^ 19 ≤ D.M)
  have hfk : (0 : ℝ) ≤ D.f * D.k := by positivity
  have hδfk : D.f * D.k * δ ≤ D.f * D.k * (9 * D.logB / 8) := mul_le_mul_of_nonneg_left hδ' hfk
  rw [← log_le_log_iff (by positivity) ratio_pos, log_pow, log_exp]
  push_cast
  linarith

end New.Data
#print axioms New.Data.mainSecondMoment_ratio_ge_nine_of_lower

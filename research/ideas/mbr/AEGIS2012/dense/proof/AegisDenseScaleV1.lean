import AegisFrameV1

/-!
# Scaling the signed remainder with a separate bound on the ratio of places

The comparison A ≤ B t enters the main term and the secondary error.
Specialising t to x^η leaves only L and its sixth root to be bounded
using L ≤ x^ε + 1.
-/

namespace AegisOmega.Discrete.Lift
open Real

lemma normalize_dense {A B m x L φ R U V : ℝ} (Z t : ℝ) (ha : 0 ≤ A) (hb : 0 < B) (hx : 0 < x)
    (hl : 0 ≤ L) (hZ : 0 ≤ Z) (ht : 0 ≤ t) (hp : 0 ≤ φ) (hr : A ≤ B*t) (hm : √x ≤ m)
    (hU : x*U ≤ 1) (hV : -(x*V) ≤ 1)
    (h : m * (B*(R-U) + A*V) ≤ 275*(A*φ*(L*Z))) :
    x*R ≤ 275*φ*(t*L*Z)*√x + (1+t) := by
  have hm' := (sqrt_pos.mpr hx).trans_le hm
  have hk : x ≤ m*√x := by
    simpa [mul_self_sqrt hx.le] using mul_le_mul_of_nonneg_right hm (sqrt_nonneg x)
  have hcost : 275*(A*φ*(L*Z))*x ≤ 275*(B*t*φ*(L*Z))*(m*√x) := by
    gcongr
  apply le_of_mul_le_mul_left _ (mul_pos hm' hb)
  linarith only [mul_le_mul_of_nonneg_right h hx.le, hcost,
    mul_le_mul_of_nonneg_left hU (mul_pos hm' hb).le,
    mul_le_mul_of_nonneg_left hV (mul_nonneg hm'.le ha), mul_le_mul_of_nonneg_left hr hm'.le]

lemma scale_dense {φ L x ε η β : ℝ} (hp : 0 ≤ φ) (hl : 0 < L) (hx : 1 ≤ x)
    (he : 0 < ε) (hη : 0 < η) (hb : 1/2 + (7/6)*ε + η ≤ β) (h : L ≤ x^ε+1) :
    275*φ*(x^η*L*Real.exp (Real.log L / 6))*√x + (1+x^η) ≤ (1100*φ+2) * x^β := by
  have hx' := zero_lt_one.trans_le hx
  have h₁ := one_le_rpow hx he.le
  have h₂ : L ≤ 2 * x^ε := by linarith
  have hu : 1+x^η ≤ 2 * x^β := by
    linarith only [one_le_rpow hx hη.le,
      rpow_le_rpow_of_exponent_le hx (show η ≤ β by linarith only [he, hb])]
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
  have hv : x^η * L * exp (log L / 6) * √x ≤ 4*x^β := by
    calc
      _ ≤ x^η * (2 * x^ε) * (2 * x^(ε*(1/6:ℝ))) * √x := by gcongr
      _ = 4 * (x^η * x^ε * x^(ε*(1/6:ℝ)) * x^(1/2:ℝ)) := by
        rw [sqrt_eq_rpow]
        ring
      _ ≤ _ := by
        rw [← Real.rpow_add hx', ← Real.rpow_add hx', ← Real.rpow_add hx']
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le hx (by linarith only [hb])) (by norm_num)
  linarith only [hu,mul_le_mul_of_nonneg_left hv hp]

#print axioms normalize_dense
#print axioms scale_dense
end AegisOmega.Discrete.Lift

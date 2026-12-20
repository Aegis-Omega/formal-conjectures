import AegisDenseScaleV1

/-!
# An explicit coefficient for the second scale

Keep the extra cost t outside all powers of x. All that is needed is t ≥ 1.
No uniformity in ε or in the starting point is assumed.
-/
namespace AegisOmega.Discrete.Lift
open Real Filter

theorem quantitative_scale {φ x L t ε ρ : ℝ} (hp : 0 ≤ φ) (hx : 1 ≤ x)
    (hl : 0 < L) (ht : 1 ≤ t) (he : 0 < ε) (hρ : 0 < ρ)
    (h : L ≤ x^ε + 1) (hg : 2 ≤ ρ * x^ε) :
    275*φ*(t*L*exp (log L / 6))*√x + (1+t) ≤
      (275*φ*(1+ρ)^2+ρ)*t*x^((1:ℝ)/2+(7/6)*ε) := by
  have hx' := zero_lt_one.trans_le hx
  have ht' := zero_lt_one.trans_le ht
  let β : ℝ := 1/2+(7/6)*ε
  have h₂ : L ≤ (1+ρ)*x^ε := by linarith
  have hu : 1+t ≤ ρ*t*x^β := by
    have hβ : ε ≤ β := by unfold β; linarith
    have hβ' := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx hβ) hρ.le
    have hb : 2 ≤ ρ*x^β := hg.trans hβ'
    linarith only [ht,mul_le_mul_of_nonneg_right hb ht'.le]
  have hZ : exp (log L / 6) ≤ (1+ρ)*x^(ε*(1/6:ℝ)) := by
    have ha : (1+ρ)^(1/6:ℝ) ≤ 1+ρ := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
        (show (1:ℝ) ≤ 1+ρ by linarith) (by norm_num : (1/6:ℝ) ≤ 1)
    calc
      _ = L^(1/6:ℝ) := by rw [rpow_def_of_pos hl]; congr 1; ring
      _ ≤ ((1+ρ)*x^ε)^(1/6:ℝ) := rpow_le_rpow hl.le h₂ (by norm_num)
      _ ≤ _ := by
        rw [mul_rpow (by positivity) (by positivity),rpow_mul hx'.le]
        exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hv : t*L*exp (log L / 6)*√x ≤ (1+ρ)^2*t*x^β := by
    calc
      _ ≤ t*((1+ρ)*x^ε)*((1+ρ)*x^(ε*(1/6:ℝ)))*√x := by gcongr
      _ = (1+ρ)^2*t*(x^ε*x^(ε*(1/6:ℝ))*x^(1/2:ℝ)) := by
        rw [sqrt_eq_rpow]
        ring
      _ = _ := by
        rw [← Real.rpow_add hx',← Real.rpow_add hx']
        rw [show ε+ε*(1/6:ℝ)+1/2 = β by unfold β; ring]
  change _ ≤ (275*φ*(1+ρ)^2+ρ)*t*x^β
  linarith only [hu,mul_le_mul_of_nonneg_left hv hp]

/-- A coefficient strictly above 275 φ can be realised by a fixed ρ > 0. -/
lemma coefficient_room {φ c : ℝ} (hp : 0 ≤ φ) (hc : 275*φ < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ 275*φ*(1+ρ)^2+ρ ≤ c := by
  let ρ := min (1:ℝ) ((c-275*φ)/(825*φ+1))
  have ho : 0 < ρ := lt_min zero_lt_one (div_pos (sub_pos.mpr hc) (by positivity))
  have hm : ρ*(825*φ+1) ≤ c-275*φ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hi : ρ ≤ 1 := min_le_left ..
  exact ⟨ρ,ho, by nlinarith only [hm,mul_nonneg hp (mul_nonneg ho.le (sub_nonneg.mpr hi))]⟩

#print axioms quantitative_scale
#print axioms coefficient_room
end AegisOmega.Discrete.Lift

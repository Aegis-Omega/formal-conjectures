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
import CvSNoSlackCoreL138V1

/-!
# Calculus for the 13/8 low-band slack cells

The boundary sum of `hcert` in real form (`B_eq`): with `L = 327/200` and the shared Lean-convention `d'`,
`B t = cB₀ A₀-free … = Σ_j cB_j t^j cs_j(tL)`, `cB = 2 (d'₀, −d'₁, −d'₂, d'₃)`, `cs_j = cos` for even `j`, `sin` for odd `j`.
`Q = −P + B/Wt` (`Q_eq`), its derivatives `Qd`, `Qdd`, and the second-order Taylor lower bound `taylor_lower`
(from monotonicity on `[c, t]` or `[t, c]` and the mean value bound for `Qd`). Not RH.
-/

open Finset Complex

namespace AEGIS.CvSLowBandDerivL138V1

open AEGIS.CvSNoSlackCoreL138V1 AEGIS.RHKreinZetaBridgeV1 AEGIS.RHKreinZetaBridgeV3

/-! ### The amplitudes `A_j = t^j/(t² + 1/4)²` and their derivatives -/

noncomputable def A0 (t : ℝ) : ℝ := (t ^ 0 / (t ^ 2 + 1 / 4) ^ 2)
noncomputable def Ad0 (t : ℝ) : ℝ := (-(4 * t ^ 1 / (t ^ 2 + 1 / 4) ^ 3))
noncomputable def Add0 (t : ℝ) : ℝ := (-4 * t ^ 0 / (t ^ 2 + 1 / 4) ^ 3 + 24 * t ^ 2 / (t ^ 2 + 1 / 4) ^ 4)

theorem hasDerivAt_A0 (t : ℝ) : HasDerivAt A0 (Ad0 t) t := by
  have hu : (t ^ 2 + 1 / 4 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1 / 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 / 4 : ℝ)
  have h := ((hasDerivAt_pow 0 t)).div (h1.pow 2) (pow_ne_zero 2 hu)
  unfold A0 Ad0
  exact h.congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)

theorem hasDerivAt_Ad0 (t : ℝ) : HasDerivAt Ad0 (Add0 t) t := by
  have hu : (t ^ 2 + 1 / 4 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1 / 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 / 4 : ℝ)

  have hb := ((hasDerivAt_pow 1 t).const_mul (4 : ℝ)).div (h1.pow 3) (pow_ne_zero 3 hu)
  unfold Ad0 Add0
  exact hb.neg.congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)

noncomputable def A1 (t : ℝ) : ℝ := (t ^ 1 / (t ^ 2 + 1 / 4) ^ 2)
noncomputable def Ad1 (t : ℝ) : ℝ := (1 * t ^ 0 / (t ^ 2 + 1 / 4) ^ 2 - 4 * t ^ 2 / (t ^ 2 + 1 / 4) ^ 3)
noncomputable def Add1 (t : ℝ) : ℝ := (-12 * t ^ 1 / (t ^ 2 + 1 / 4) ^ 3 + 24 * t ^ 3 / (t ^ 2 + 1 / 4) ^ 4)

theorem hasDerivAt_A1 (t : ℝ) : HasDerivAt A1 (Ad1 t) t := by
  have hu : (t ^ 2 + 1 / 4 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1 / 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 / 4 : ℝ)
  have h := ((hasDerivAt_pow 1 t)).div (h1.pow 2) (pow_ne_zero 2 hu)
  unfold A1 Ad1
  exact h.congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)

theorem hasDerivAt_Ad1 (t : ℝ) : HasDerivAt Ad1 (Add1 t) t := by
  have hu : (t ^ 2 + 1 / 4 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1 / 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 / 4 : ℝ)

  have ha := ((hasDerivAt_pow 0 t).const_mul (1 : ℝ)).div (h1.pow 2) (pow_ne_zero 2 hu)
  have hb := ((hasDerivAt_pow 2 t).const_mul (4 : ℝ)).div (h1.pow 3) (pow_ne_zero 3 hu)
  unfold Ad1 Add1
  exact (ha.sub hb).congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)

noncomputable def A2 (t : ℝ) : ℝ := (t ^ 2 / (t ^ 2 + 1 / 4) ^ 2)
noncomputable def Ad2 (t : ℝ) : ℝ := (2 * t ^ 1 / (t ^ 2 + 1 / 4) ^ 2 - 4 * t ^ 3 / (t ^ 2 + 1 / 4) ^ 3)
noncomputable def Add2 (t : ℝ) : ℝ := (2 * t ^ 0 / (t ^ 2 + 1 / 4) ^ 2 - 20 * t ^ 2 / (t ^ 2 + 1 / 4) ^ 3 + 24 * t ^ 4 / (t ^ 2 + 1 / 4) ^ 4)

theorem hasDerivAt_A2 (t : ℝ) : HasDerivAt A2 (Ad2 t) t := by
  have hu : (t ^ 2 + 1 / 4 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1 / 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 / 4 : ℝ)
  have h := ((hasDerivAt_pow 2 t)).div (h1.pow 2) (pow_ne_zero 2 hu)
  unfold A2 Ad2
  exact h.congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)

theorem hasDerivAt_Ad2 (t : ℝ) : HasDerivAt Ad2 (Add2 t) t := by
  have hu : (t ^ 2 + 1 / 4 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1 / 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 / 4 : ℝ)

  have ha := ((hasDerivAt_pow 1 t).const_mul (2 : ℝ)).div (h1.pow 2) (pow_ne_zero 2 hu)
  have hb := ((hasDerivAt_pow 3 t).const_mul (4 : ℝ)).div (h1.pow 3) (pow_ne_zero 3 hu)
  unfold Ad2 Add2
  exact (ha.sub hb).congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)

noncomputable def A3 (t : ℝ) : ℝ := (t ^ 3 / (t ^ 2 + 1 / 4) ^ 2)
noncomputable def Ad3 (t : ℝ) : ℝ := (3 * t ^ 2 / (t ^ 2 + 1 / 4) ^ 2 - 4 * t ^ 4 / (t ^ 2 + 1 / 4) ^ 3)
noncomputable def Add3 (t : ℝ) : ℝ := (6 * t ^ 1 / (t ^ 2 + 1 / 4) ^ 2 - 28 * t ^ 3 / (t ^ 2 + 1 / 4) ^ 3 + 24 * t ^ 5 / (t ^ 2 + 1 / 4) ^ 4)

theorem hasDerivAt_A3 (t : ℝ) : HasDerivAt A3 (Ad3 t) t := by
  have hu : (t ^ 2 + 1 / 4 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1 / 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 / 4 : ℝ)
  have h := ((hasDerivAt_pow 3 t)).div (h1.pow 2) (pow_ne_zero 2 hu)
  unfold A3 Ad3
  exact h.congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)

theorem hasDerivAt_Ad3 (t : ℝ) : HasDerivAt Ad3 (Add3 t) t := by
  have hu : (t ^ 2 + 1 / 4 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1 / 4) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 / 4 : ℝ)

  have ha := ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).div (h1.pow 2) (pow_ne_zero 2 hu)
  have hb := ((hasDerivAt_pow 4 t).const_mul (4 : ℝ)).div (h1.pow 3) (pow_ne_zero 3 hu)
  unfold Ad3 Add3
  exact (ha.sub hb).congr_deriv (by simp only [Pi.pow_apply]; field_simp; ring)


/-! ### The boundary sum in real form -/

def cB : Fin 4 → ℚ := fun l => 2 * dR l * ![1, -1, -1, 1] l

theorem B_eq (t : ℝ) : B t = (cB 0 : ℝ) * Real.cos (t * (327 / 200)) +
    (cB 1 : ℝ) * t * Real.sin (t * (327 / 200)) + (cB 2 : ℝ) * t ^ 2 * Real.cos (t * (327 / 200)) +
    (cB 3 : ℝ) * t ^ 3 * Real.sin (t * (327 / 200)) := by
  unfold B
  rw [Fin.sum_univ_four]
  simp only [show jB 0 = 0 from rfl, show jB 1 = 1 from rfl, show jB 2 = 2 from rfl,
    show jB 3 = 3 from rfl, dC, cB, show (![1, -1, -1, 1] : Fin 4 → ℚ) 0 = 1 from rfl,
    show (![1, -1, -1, 1] : Fin 4 → ℚ) 1 = -1 from rfl, show (![1, -1, -1, 1] : Fin 4 → ℚ) 2 = -1 from rfl,
    show (![1, -1, -1, 1] : Fin 4 → ℚ) 3 = 1 from rfl]
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  rw [show (↑(t * (327 / 200)) * I : ℂ) = ((t * (327 / 200) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [mul_pow, pow_zero, pow_one, I_sq, hI3, one_mul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.one_re, Complex.one_im, ← Complex.ofReal_pow]
  push_cast
  ring

/-! ### `Q = −P + B/Wt` -/

noncomputable def Lr : ℝ := 327 / 200

noncomputable def Q (t : ℝ) : ℝ :=
  -P t + ((cB 0 : ℝ) * A0 t * Real.cos (t * Lr) + (cB 1 : ℝ) * A1 t * Real.sin (t * Lr) +
    (cB 2 : ℝ) * A2 t * Real.cos (t * Lr) + (cB 3 : ℝ) * A3 t * Real.sin (t * Lr))

theorem Q_eq (t : ℝ) : Q t = -P t + B t / Wt t := by
  have hW : Wt t ≠ 0 := by unfold Wt; positivity
  rw [B_eq]
  unfold Q A0 A1 A2 A3 Lr Wt
  field_simp

/-- `Q′`. -/
noncomputable def Qd (t : ℝ) : ℝ :=
  (ppw 1 * Real.log 2 * Real.sin (t * Real.log 2) + ppw 2 * Real.log 3 * Real.sin (t * Real.log 3) +
    ppw 3 * Real.log 4 * Real.sin (t * Real.log 4) + ppw 4 * Real.log 5 * Real.sin (t * Real.log 5)) +
  ((cB 0 : ℝ) * (Ad0 t * Real.cos (t * Lr) - A0 t * Lr * Real.sin (t * Lr)) +
    (cB 1 : ℝ) * (Ad1 t * Real.sin (t * Lr) + A1 t * Lr * Real.cos (t * Lr)) +
    (cB 2 : ℝ) * (Ad2 t * Real.cos (t * Lr) - A2 t * Lr * Real.sin (t * Lr)) +
    (cB 3 : ℝ) * (Ad3 t * Real.sin (t * Lr) + A3 t * Lr * Real.cos (t * Lr)))

/-- `Q″`. -/
noncomputable def Qdd (t : ℝ) : ℝ :=
  (ppw 1 * Real.log 2 ^ 2 * Real.cos (t * Real.log 2) + ppw 2 * Real.log 3 ^ 2 * Real.cos (t * Real.log 3) +
    ppw 3 * Real.log 4 ^ 2 * Real.cos (t * Real.log 4) + ppw 4 * Real.log 5 ^ 2 * Real.cos (t * Real.log 5)) +
  ((cB 0 : ℝ) * (Add0 t * Real.cos (t * Lr) - 2 * Ad0 t * Lr * Real.sin (t * Lr) - A0 t * Lr ^ 2 * Real.cos (t * Lr)) +
    (cB 1 : ℝ) * (Add1 t * Real.sin (t * Lr) + 2 * Ad1 t * Lr * Real.cos (t * Lr) - A1 t * Lr ^ 2 * Real.sin (t * Lr)) +
    (cB 2 : ℝ) * (Add2 t * Real.cos (t * Lr) - 2 * Ad2 t * Lr * Real.sin (t * Lr) - A2 t * Lr ^ 2 * Real.cos (t * Lr)) +
    (cB 3 : ℝ) * (Add3 t * Real.sin (t * Lr) + 2 * Ad3 t * Lr * Real.cos (t * Lr) - A3 t * Lr ^ 2 * Real.sin (t * Lr)))

theorem hasDerivAt_cosl (l t : ℝ) : HasDerivAt (fun t => Real.cos (t * l)) (-(Real.sin (t * l)) * l) t := by
  simpa using ((hasDerivAt_id t).mul_const l).cos

theorem hasDerivAt_sinl (l t : ℝ) : HasDerivAt (fun t => Real.sin (t * l)) (Real.cos (t * l) * l) t := by
  simpa using ((hasDerivAt_id t).mul_const l).sin

theorem hasDerivAt_Q (t : ℝ) : HasDerivAt Q (Qd t) t := by
  have p := fun (w l : ℝ) => (hasDerivAt_cosl l t).const_mul w
  have h := ((((p (ppw 1) (Real.log 2)).add (p (ppw 2) (Real.log 3))).add (p (ppw 3) (Real.log 4))).add
    (p (ppw 4) (Real.log 5))).neg.add
    (((((hasDerivAt_A0 t).mul (hasDerivAt_cosl Lr t)).const_mul (cB 0 : ℝ)).add
      (((hasDerivAt_A1 t).mul (hasDerivAt_sinl Lr t)).const_mul (cB 1 : ℝ))).add
      (((hasDerivAt_A2 t).mul (hasDerivAt_cosl Lr t)).const_mul (cB 2 : ℝ)) |>.add
      (((hasDerivAt_A3 t).mul (hasDerivAt_sinl Lr t)).const_mul (cB 3 : ℝ)))
  refine (h.congr_deriv (by unfold Qd; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
  unfold Q P
  ring

theorem hasDerivAt_Qd (t : ℝ) : HasDerivAt Qd (Qdd t) t := by
  have p := fun (w l : ℝ) => (hasDerivAt_sinl l t).const_mul (w * l)
  have q0 := ((hasDerivAt_Ad0 t).mul (hasDerivAt_cosl Lr t)).sub
    (((hasDerivAt_A0 t).const_mul Lr |>.mul (hasDerivAt_sinl Lr t)))
  have q1 := ((hasDerivAt_Ad1 t).mul (hasDerivAt_sinl Lr t)).add
    (((hasDerivAt_A1 t).const_mul Lr |>.mul (hasDerivAt_cosl Lr t)))
  have q2 := ((hasDerivAt_Ad2 t).mul (hasDerivAt_cosl Lr t)).sub
    (((hasDerivAt_A2 t).const_mul Lr |>.mul (hasDerivAt_sinl Lr t)))
  have q3 := ((hasDerivAt_Ad3 t).mul (hasDerivAt_sinl Lr t)).add
    (((hasDerivAt_A3 t).const_mul Lr |>.mul (hasDerivAt_cosl Lr t)))
  have h := ((((p (ppw 1) (Real.log 2)).add (p (ppw 2) (Real.log 3))).add (p (ppw 3) (Real.log 4))).add
    (p (ppw 4) (Real.log 5))).add
    ((((q0.const_mul (cB 0 : ℝ)).add (q1.const_mul (cB 1 : ℝ))).add (q2.const_mul (cB 2 : ℝ))).add
      (q3.const_mul (cB 3 : ℝ)))
  refine (h.congr_deriv (by unfold Qdd; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  unfold Qd
  ring

/-! ### Second-order Taylor lower bound -/

theorem taylor_lower {f f' f'' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : ∀ s, HasDerivAt f' (f'' s) s) {c r M : ℝ} (hM : ∀ s ∈ Set.Icc (c - r) (c + r), |f'' s| ≤ M)
    {t : ℝ} (ht : |t - c| ≤ r) : f c - |f' c| * r - M * r ^ 2 / 2 ≤ f t := by
  have hr : 0 ≤ r := (abs_nonneg _).trans ht
  have hcI : c ∈ Set.Icc (c - r) (c + r) := ⟨by linarith, by linarith⟩
  have lip : ∀ s ∈ Set.Icc (c - r) (c + r), |f' s - f' c| ≤ M * |s - c| := by
    intro s hs
    have := (convex_Icc (c - r) (c + r)).norm_image_sub_le_of_norm_deriv_le
      (f := f') (C := M) (fun x _ => (hf' x).differentiableAt)
      (fun x hx => by rw [(hf' x).deriv, Real.norm_eq_abs]; exact hM x hx) hcI hs
    simpa [Real.norm_eq_abs] using this
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM c hcI)
  set k : ℝ → ℝ := fun s => f s - f c - f' c * (s - c) + M * (s - c) ^ 2 / 2 with hk
  have hkd : ∀ s, HasDerivAt k (f' s - f' c + M * (s - c)) s := fun s => by
    have h := ((((hf s).sub_const (f c)).sub (((hasDerivAt_id' s).sub_const c).const_mul (f' c))).add
      ((((hasDerivAt_id' s).sub_const c).pow 2).const_mul M |>.div_const 2))
    exact h.congr_deriv (by first | (norm_num; ring) | norm_num | ring)
  have hkc : k c = 0 := by simp [hk]
  have htI : t ∈ Set.Icc (c - r) (c + r) := by
    rw [abs_le] at ht; exact ⟨by linarith, by linarith⟩
  have key : 0 ≤ k t := by
    rcases le_total c t with hct | htc
    · have mono : MonotoneOn k (Set.Icc c t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc c t)
        · exact fun x _ => (hkd x).continuousAt.continuousWithinAt
        · exact fun x _ => (hkd x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hkd x).deriv]
          have hxI : x ∈ Set.Icc (c - r) (c + r) := ⟨by linarith [hx.1], by linarith [hx.2, htI.2]⟩
          have := lip x hxI
          rw [abs_of_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x - c)] at this
          have := (abs_le.mp this).1
          linarith
      have := mono ⟨le_rfl, hct⟩ ⟨hct, le_rfl⟩ hct
      linarith
    · have anti : AntitoneOn k (Set.Icc t c) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t c)
        · exact fun x _ => (hkd x).continuousAt.continuousWithinAt
        · exact fun x _ => (hkd x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hkd x).deriv]
          have hxI : x ∈ Set.Icc (c - r) (c + r) := ⟨by linarith [hx.1, htI.1], by linarith [hx.2]⟩
          have := lip x hxI
          rw [abs_of_nonpos (by linarith [hx.2] : x - c ≤ (0 : ℝ))] at this
          have := (abs_le.mp this).2
          linarith
      have := anti ⟨le_rfl, htc⟩ ⟨htc, le_rfl⟩ htc
      linarith
  have e1 : -(|f' c| * r) ≤ f' c * (t - c) := by
    have := abs_mul (f' c) (t - c)
    have h2 : |f' c * (t - c)| ≤ |f' c| * r := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
    linarith [neg_abs_le (f' c * (t - c))]
  have e2 : M * (t - c) ^ 2 / 2 ≤ M * r ^ 2 / 2 := by
    have : (t - c) ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    nlinarith
  simp only [hk] at key
  linarith

end AEGIS.CvSLowBandDerivL138V1

#print axioms AEGIS.CvSLowBandDerivL138V1.B_eq
#print axioms AEGIS.CvSLowBandDerivL138V1.Q_eq
#print axioms AEGIS.CvSLowBandDerivL138V1.hasDerivAt_Q
#print axioms AEGIS.CvSLowBandDerivL138V1.hasDerivAt_Qd
#print axioms AEGIS.CvSLowBandDerivL138V1.taylor_lower

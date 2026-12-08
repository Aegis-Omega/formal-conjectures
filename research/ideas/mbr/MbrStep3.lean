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

import Mathlib
import VortexMobiusResonanceV1
import MbrStep3Sig
import MbrFourier

namespace VortexIdeas.MobiusResonanceV1
open Finset VortexIdeas.MbrFourier

section Assembly
variable {d : ℕ}

lemma sig_add_two_d (hd : 0 < d) (x : ℕ) : sig d (x + 2 * d) = sig d x := by
  rw [show x + 2 * d = (x + d) + d by ring, sig_add_d hd, sig_add_d hd]; ring

noncomputable def hc (d : ℕ) (x : ℕ) : ℂ := (hw d x : ℂ)

lemma hc_periodic (hd : 0 < d) (x : ℕ) : hc d (x + 2 * d) = hc d x := by
  simp [hc, hw, sig_add_two_d hd]

lemma hc_step (d y : ℕ) : ‖hc d (y + 1) - hc d y‖ ≤ 1 := by
  have : hc d (y + 1) - hc d y = ((r d y : ℤ) : ℂ) := by
    simp only [hc, hw, sig_succ]; push_cast; ring
  rw [this]
  have : |(r d y : ℝ)| ≤ 1 := by
    have h := abs_r_mul d d y
    unfold r at h ⊢
    rw [show ((-1 : ℤ) ^ (y / d) * (-1) ^ (y / d)) = 1 from sq_neg_one_pow _] at h
    rcases neg_one_pow_eq_or ℤ (y / d) with h1 | h1 <;> simp [h1]
  rw [show (((r d y : ℤ) : ℂ)) = (((r d y : ℤ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs]
  exact this

/-- Fourier data of `h_d`. -/
noncomputable def hh (d j : ℕ) : ℂ := coef (2 * d) (hc d) j

/-- Resonant constant and non-resonant weight for the progression `t ↦ t·f`. -/
noncomputable def cres (d f : ℕ) : ℂ :=
  ∑ j ∈ range (2 * d), if (ω (2 * d) ^ j) ^ f = 1 then hh d j else 0

noncomputable def Bw (d f : ℕ) : ℝ := ∑ j ∈ range (2 * d), ‖hh d j‖ * F ((ω (2 * d) ^ j) ^ f)

lemma Bw_nonneg (d f : ℕ) : 0 ≤ Bw d f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (F_nonneg _)

/-- **Progression lemma**: `‖∑_{t<T} h_d(t f) - T·c_f‖ ≤ B_d(f)`. -/
theorem prog_bound (hd : 0 < d) (f T : ℕ) :
    ‖∑ t ∈ range T, hc d (t * f) - T * cres d f‖ ≤ Bw d f := by
  have hP : 0 < 2 * d := by omega
  have hinv : ∀ t, hc d (t * f) = ∑ j ∈ range (2 * d), hh d j * ((ω (2 * d) ^ j) ^ f) ^ t := by
    intro t
    rw [inversion hP (hc_periodic hd) (t * f)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hh, ← pow_mul, ← pow_mul]; ring_nf
  simp_rw [hinv]
  rw [Finset.sum_comm, cres, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ range (2 * d), ‖∑ t ∈ range T, hh d j * ((ω (2 * d) ^ j) ^ f) ^ t -
      T * (if (ω (2 * d) ^ j) ^ f = 1 then hh d j else 0)‖ ≤ ‖hh d j‖ * F ((ω (2 * d) ^ j) ^ f) := by
    intro j _
    rw [← Finset.mul_sum]
    by_cases h1 : (ω (2 * d) ^ j) ^ f = 1
    · rw [if_pos h1, F, if_pos h1, h1]; simp; ring
    · rw [if_neg h1, mul_zero, sub_zero, norm_mul, F, if_neg h1]
      refine mul_le_mul_of_nonneg_left (norm_geom_le ?_ h1 T) (norm_nonneg _)
      rw [← pow_mul]; exact norm_ω_pow hP _
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)

/-- Steps 1–2 combined with the progression lemma, in `ℂ`. -/
lemma S_vs_c {d e : ℕ} (hd : 0 < d) (T ρ : ℕ) (hρ : ρ ≤ e) :
    ‖((S d e (T * e + ρ) : ℤ) : ℂ) + 2 * T * cres d (d + e)‖ ≤ 3 * d + 2 * Bw d (d + e) := by
  have h1 := S_approx hd e T ρ hρ
  have h2 := prog_bound hd (d + e) T
  have hcast : ((S d e (T * e + ρ) : ℤ) : ℂ) + 2 * ∑ t ∈ range T, hc d (t * (d + e)) =
      (((S d e (T * e + ρ) : ℝ) + 2 * ∑ t ∈ range T, hw d (t * (d + e)) : ℝ) : ℂ) := by
    simp [hc]
  have hsplit : ((S d e (T * e + ρ) : ℤ) : ℂ) + 2 * T * cres d (d + e) =
      (((S d e (T * e + ρ) : ℤ) : ℂ) + 2 * ∑ t ∈ range T, hc d (t * (d + e))) -
        2 * (∑ t ∈ range T, hc d (t * (d + e)) - T * cres d (d + e)) := by ring
  rw [hsplit]
  calc _ ≤ ‖((S d e (T * e + ρ) : ℤ) : ℂ) + 2 * ∑ t ∈ range T, hc d (t * (d + e))‖ +
        ‖2 * (∑ t ∈ range T, hc d (t * (d + e)) - T * cres d (d + e))‖ := norm_sub_le _ _
    _ ≤ 3 * d + 2 * Bw d (d + e) := by
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, norm_mul]
        simp only [Complex.norm_ofNat]
        linarith

lemma S_period {d e : ℕ} (hd : 0 < d) (he : 0 < e) (q M : ℕ) :
    S d e (2 * Nat.lcm d e * q + M) = q * S d e (2 * Nat.lcm d e) + S d e M := by
  have hf : ∀ n, r d (n + 2 * Nat.lcm d e) * r e (n + 2 * Nat.lcm d e) = r d n * r e n :=
    fun n => prod_period hd he n
  unfold S
  rw [Finset.sum_range_add, sum_full_periods (f := fun n => r d n * r e n) hf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := periodic_rep (f := fun n => r d n * r e n) hf i q
  rw [show 2 * Nat.lcm d e * q + i = i + 2 * Nat.lcm d e * q by ring, this]

/-- **New pair bound**: for every `M`,
`|S_{de}(M) - M·S_{de}(L)/L| ≤ 11d + 6·B_d(d+e)`, `L = 2·lcm(d,e)`. -/
theorem pair_bound_fourier {d e : ℕ} (hd : 0 < d) (he : 0 < e) (M : ℕ) :
    |(S d e M : ℝ) - M * ((S d e (2 * Nat.lcm d e) : ℝ) / (2 * Nat.lcm d e : ℕ))| ≤
      11 * d + 6 * Bw d (d + e) := by
  set L := 2 * Nat.lcm d e with hLdef
  have hL0 : 0 < L := by have := Nat.lcm_pos hd he; omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  obtain ⟨K, hK⟩ : e ∣ L := Dvd.dvd.mul_left (Nat.dvd_lcm_right d e) 2
  have hK0 : 0 < K := by rcases Nat.eq_zero_or_pos K with h | h
                         · rw [h, mul_zero] at hK; omega
                         · exact h
  set c := cres d (d + e)
  set B := Bw d (d + e)
  set E : ℝ := 3 * d + 2 * B
  have hB := Bw_nonneg d (d + e)
  -- full period
  have hLc : ‖((S d e L : ℤ) : ℂ) + 2 * K * c‖ ≤ E := by
    have := S_vs_c (e := e) hd K 0 (Nat.zero_le _)
    rwa [add_zero, mul_comm K e, ← hK] at this
  have hSL0 : (0 : ℝ) ≤ S d e L := by
    have : (0 : ℤ) ≤ S d e L := by rw [S, hLdef, resonance hd he]; split_ifs <;> positivity
    exact_mod_cast this
  have hSL : (S d e L : ℝ) ≤ 2 * d := by
    have hg : (Nat.gcd d e : ℤ) ≤ d := by exact_mod_cast Nat.gcd_le_left e hd
    have : S d e L ≤ 2 * (d : ℤ) := by
      rw [S, hLdef, resonance hd he]; split_ifs <;> omega
    exact_mod_cast this
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have hc : 2 * K * ‖c‖ ≤ E + 2 * d := by
    have h := norm_sub_le (((S d e L : ℤ) : ℂ) + 2 * K * c) ((S d e L : ℤ) : ℂ)
    rw [add_sub_cancel_left, norm_mul, norm_mul] at h
    simp only [Complex.norm_ofNat, Complex.norm_natCast] at h
    have : ‖((S d e L : ℤ) : ℂ)‖ ≤ 2 * d := by
      rw [show ((S d e L : ℤ) : ℂ) = (((S d e L : ℤ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSL0]; exact hSL
    linarith
  have hc' : 2 * ‖c‖ ≤ E + 2 * d := by
    have : 2 * ‖c‖ ≤ 2 * K * ‖c‖ := by nlinarith [norm_nonneg c]
    linarith
  -- reduce M modulo L
  set M' := M % L
  have hM : M = L * (M / L) + M' := (Nat.div_add_mod M L).symm
  have hred : (S d e M : ℝ) - M * ((S d e L : ℝ) / L) = (S d e M' : ℝ) - M' * ((S d e L : ℝ) / L) := by
    have hS := S_period hd he (M / L) M'
    rw [← hLdef, ← hM] at hS
    have hMr : (M : ℝ) = L * ((M / L : ℕ) : ℝ) + M' := by exact_mod_cast hM
    rw [hS, Int.cast_add, Int.cast_mul, Int.cast_natCast, hMr]; field_simp; ring
  rw [hred]
  have hM'L : M' < L := Nat.mod_lt M hL0
  set T' := M' / e; set ρ' := M' % e
  have hρ' : ρ' ≤ e := (Nat.mod_lt M' he).le
  have hM' : M' = T' * e + ρ' := by rw [mul_comm]; exact (Nat.div_add_mod M' e).symm
  have hT'c : ‖((S d e M' : ℤ) : ℂ) + 2 * T' * c‖ ≤ E := by
    have := S_vs_c (e := e) hd T' ρ' hρ'; rwa [← hM'] at this
  have her : (0 : ℝ) < e := by exact_mod_cast he
  have hLK : (L : ℝ) = K * e := by rw [hK]; push_cast; ring
  -- the algebraic identity
  have hid : (((S d e M' : ℝ) - M' * ((S d e L : ℝ) / L) : ℝ) : ℂ) =
      (((S d e M' : ℤ) : ℂ) + 2 * T' * c) - ((M' : ℂ) / L) * (((S d e L : ℤ) : ℂ) + 2 * K * c) +
        2 * c * (((M' : ℝ) / e - T' : ℝ) : ℂ) := by
    have hLc' : (L : ℂ) = K * e := by exact_mod_cast hLK
    have hL0' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    have he0' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    have hK0' : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    push_cast
    rw [hLc'] at hL0' ⊢
    field_simp
    ring
  have hfrac : |(M' : ℝ) / e - T'| ≤ 1 := by
    have h1 : (M' : ℝ) = T' * e + ρ' := by exact_mod_cast hM'
    have h2 : (ρ' : ℝ) < e := by exact_mod_cast Nat.mod_lt M' he
    rw [h1, add_div, mul_div_cancel_right₀ _ her.ne', add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
    rw [div_le_one her]; exact h2.le
  have hM'Lr : (M' : ℝ) / L ≤ 1 := by
    rw [div_le_one hLr]; exact_mod_cast hM'L.le
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hid]
  calc _ ≤ ‖((S d e M' : ℤ) : ℂ) + 2 * T' * c‖ +
        ‖((M' : ℂ) / L) * (((S d e L : ℤ) : ℂ) + 2 * K * c)‖ +
        ‖2 * c * (((M' : ℝ) / e - T' : ℝ) : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ E + 1 * E + (E + 2 * d) * 1 := by
        gcongr
        · rw [norm_mul]
          have : ‖(M' : ℂ) / L‖ = (M' : ℝ) / L := by
            rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
          rw [this]
          exact mul_le_mul hM'Lr hLc (norm_nonneg _) zero_le_one
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          simp only [Complex.norm_ofNat]
          exact mul_le_mul hc' hfrac (abs_nonneg _) (by positivity)
    _ = 11 * d + 6 * B := by simp only [E]; ring

lemma sum_Icc_shift (R : ℕ) (g : ℕ → ℝ) : ∑ e ∈ Icc 1 R, g e = ∑ k ∈ range R, g (1 + k) := by
  have : Icc 1 R = Ico 1 (R + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]

/-- Per-frequency window bound: `∑_{e ≤ R} F(ζ_j^{d+e}) ≤ (R + 2d)(1 + log 2d)`. -/
lemma window_freq (hd : 0 < d) (R j : ℕ) :
    ∑ e ∈ Icc 1 R, F ((ω (2 * d) ^ j) ^ (d + e)) ≤ (R + 2 * d) * (1 + Real.log (2 * d)) := by
  have hP : 0 < 2 * d := by omega
  set ζ := ω (2 * d) ^ j
  have hζP : ζ ^ (2 * d) = 1 := by
    simp only [ζ]
    rw [← pow_mul, show j * (2 * d) = 2 * d * j by ring, pow_mul, (ω_prim hP).pow_eq_one, one_pow]
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨2 * d, hP, hζP⟩
  set Q := orderOf ζ
  have hQ : 0 < Q := orderOf_pos_iff.2 hfin
  have hQP : Q ≤ 2 * d := orderOf_le_of_pow_eq_one hP hζP
  have hprim : IsPrimitiveRoot ζ Q := IsPrimitiveRoot.orderOf ζ
  have hper : ∀ x, F (ζ ^ (x + Q)) = F (ζ ^ x) := by
    intro x; rw [pow_add, pow_orderOf_eq_one, mul_one]
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlogQ : 0 ≤ 1 + Real.log Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith [Real.log_nonneg this]
  rw [sum_Icc_shift]
  have hw := window_periodic hQ (g := fun x => F (ζ ^ x)) (fun x => F_nonneg _) hper (d + 1) R
  have hroots := sum_F_roots hQ
  rw [sum_prim_eq hQ hprim] at hw
  calc ∑ k ∈ range R, F (ζ ^ (d + (1 + k))) = ∑ k ∈ range R, F (ζ ^ (d + 1 + k)) :=
        Finset.sum_congr rfl fun k _ => by rw [add_assoc]
    _ ≤ ((R : ℝ) / Q + 1) * ∑ y ∈ range Q, F (ω Q ^ y) := hw
    _ ≤ ((R : ℝ) / Q + 1) * (Q * (1 + Real.log Q)) :=
        mul_le_mul_of_nonneg_left hroots (by positivity)
    _ = (R + Q) * (1 + Real.log Q) := by field_simp
    _ ≤ (R + 2 * d) * (1 + Real.log (2 * d)) := by
        have hQP' : (Q : ℝ) ≤ 2 * d := by exact_mod_cast hQP
        have hlog : Real.log Q ≤ Real.log (2 * d) := Real.log_le_log hQr hQP'
        apply mul_le_mul (by linarith) (by linarith) hlogQ (by positivity)

/-- **Frequency-averaged weight**: `∑_{e ≤ R} B_d(d+e) ≤ d(R + 2d)(1 + log 2d)²`. -/
theorem sum_Bw_le (hd : 0 < d) (R : ℕ) :
    ∑ e ∈ Icc 1 R, Bw d (d + e) ≤ d * (R + 2 * d) * (1 + Real.log (2 * d)) ^ 2 := by
  have hP : 0 < 2 * d := by omega
  set W : ℝ := (R + 2 * d) * (1 + Real.log (2 * d))
  have hW0 : 0 ≤ 1 + Real.log (2 * d) := by
    have : (1 : ℝ) ≤ 2 * d := by exact_mod_cast (by omega : 1 ≤ 2 * d)
    linarith [Real.log_nonneg this]
  unfold Bw
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hj : ∀ j ∈ range (2 * d), ‖hh d j‖ * ∑ e ∈ Icc 1 R, F ((ω (2 * d) ^ j) ^ (d + e)) ≤
      (1 / 2 : ℝ) * F (ω (2 * d) ^ j) * W := by
    intro j _
    have hX0 : 0 ≤ ∑ e ∈ Icc 1 R, F ((ω (2 * d) ^ j) ^ (d + e)) :=
      Finset.sum_nonneg fun _ _ => F_nonneg _
    have hX := window_freq hd R j
    by_cases h1 : ω (2 * d) ^ j = 1
    · simp [h1, F]
    · have hc := norm_coef_le hP (hc_periodic hd) (fun y => hc_step d y) h1
      have hF : F (ω (2 * d) ^ j) = 2 / ‖ω (2 * d) ^ j - 1‖ := by rw [F, if_neg h1]
      have : ‖hh d j‖ ≤ (1 / 2 : ℝ) * F (ω (2 * d) ^ j) := by
        rw [hF, hh]; convert hc using 1; ring
      exact mul_le_mul this hX hX0 (mul_nonneg (by norm_num) (F_nonneg _))
  calc _ ≤ ∑ j ∈ range (2 * d), (1 / 2 : ℝ) * F (ω (2 * d) ^ j) * W := Finset.sum_le_sum hj
    _ = (1 / 2 : ℝ) * W * ∑ j ∈ range (2 * d), F (ω (2 * d) ^ j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (1 / 2 : ℝ) * W * ((2 * d : ℕ) * (1 + Real.log (2 * d : ℕ))) :=
        mul_le_mul_of_nonneg_left (sum_F_roots hP)
          (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hW0))
    _ = d * (R + 2 * d) * (1 + Real.log (2 * d)) ^ 2 := by simp only [W]; push_cast; ring

end Assembly

/-- **Total pair error is `O(R³ log² R)`** (no large sieve). -/
theorem total_err_le (R : ℕ) :
    ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, (11 * (d : ℝ) + 6 * Bw d (d + e)) ≤
      29 * (R : ℝ) ^ 3 * (1 + Real.log (2 * R)) ^ 2 := by
  set X : ℝ := 1 + Real.log (2 * R)
  have hpt : ∀ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, (11 * (d : ℝ) + 6 * Bw d (d + e)) ≤ 29 * (R : ℝ) ^ 2 * X ^ 2 := by
    intro d hd
    have hd1 := (mem_Icc.1 hd).1; have hdR := (mem_Icc.1 hd).2
    have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hdRr : (d : ℝ) ≤ R := by exact_mod_cast hdR
    have hlog2d : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by linarith)
    have hlogle : Real.log (2 * d) ≤ Real.log (2 * R) := Real.log_le_log (by linarith) (by linarith)
    have hX1 : 1 ≤ X := by simp only [X]; linarith
    have hX2 : (1 + Real.log (2 * d)) ^ 2 ≤ X ^ 2 := by
      apply pow_le_pow_left₀ (by linarith); simp only [X]; linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hB := sum_Bw_le (d := d) (by omega) R
    have hX2' : 1 ≤ X ^ 2 := by nlinarith
    have hR2 : (d : ℝ) * (R + 2 * d) ≤ 3 * (R : ℝ) ^ 2 := by nlinarith
    have h1 : (R : ℝ) * (11 * d) ≤ 11 * (R : ℝ) ^ 2 * X ^ 2 := by nlinarith
    have h2 : (d : ℝ) * (R + 2 * d) * (1 + Real.log (2 * d)) ^ 2 ≤ 3 * (R : ℝ) ^ 2 * X ^ 2 :=
      mul_le_mul hR2 hX2 (sq_nonneg _) (by positivity)
    nlinarith
  calc _ ≤ ∑ _d ∈ Icc 1 R, 29 * (R : ℝ) ^ 2 * X ^ 2 := Finset.sum_le_sum hpt
    _ = 29 * (R : ℝ) ^ 3 * X ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

/-- Absolute pair bound in the form used by the energy argument. -/
lemma abs_S_le {d e : ℕ} (hd : 0 < d) (he : 0 < e) (N : ℕ) :
    |(S d e N : ℝ)| ≤ N * ((Nat.gcd d e : ℝ) ^ 2 / (d * e)) + (11 * d + 6 * Bw d (d + e)) := by
  have hpb := pair_bound_fourier hd he N
  set L := 2 * Nat.lcm d e
  have hL0 : 0 < Nat.lcm d e := Nat.lcm_pos hd he
  have hSL0 : (0 : ℝ) ≤ S d e L := by
    have : (0 : ℤ) ≤ S d e L := by rw [S, resonance hd he]; split_ifs <;> positivity
    exact_mod_cast this
  have hSL : (S d e L : ℝ) ≤ 2 * Nat.gcd d e := by
    have : S d e L ≤ 2 * (Nat.gcd d e : ℤ) := by rw [S, resonance hd he]; split_ifs <;> simp
    exact_mod_cast this
  have hgl : (Nat.gcd d e : ℝ) * Nat.lcm d e = d * e := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hℓ : (0 : ℝ) < Nat.lcm d e := by exact_mod_cast hL0
  have hm : (S d e L : ℝ) / (L : ℕ) ≤ (Nat.gcd d e : ℝ) ^ 2 / (d * e) := by
    have hLr : ((L : ℕ) : ℝ) = 2 * Nat.lcm d e := by simp only [L]; push_cast; ring
    rw [hLr, ← hgl, div_le_div_iff₀ (by positivity) (by positivity)]
    have hg0 : (0 : ℝ) ≤ Nat.gcd d e := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hSL (mul_nonneg hg0 hℓ.le)]
  have hm0 : (0 : ℝ) ≤ (S d e L : ℝ) / (L : ℕ) := by positivity
  have hN : (0 : ℝ) ≤ N := by positivity
  have := abs_sub_abs_le_abs_sub (S d e N : ℝ) (N * ((S d e L : ℝ) / (L : ℕ)))
  rw [abs_of_nonneg (mul_nonneg hN hm0)] at this
  nlinarith [mul_le_mul_of_nonneg_left hm hN]

/-- **Energy bound up to `R = N^{2/3}` without the large sieve** (any `|a_d| ≤ A`):
`∑_{n<N} (∑_{d ≤ R} a_d r_d(n))² ≤ A²·(N·R(1+log R)² + 29·R³(1 + log 2R)²)`. -/
theorem energy_fourier (R N : ℕ) (a : ℕ → ℝ) (A : ℝ) (ha : ∀ d ∈ Icc 1 R, |a d| ≤ A) :
    ∑ n ∈ range N, (∑ d ∈ Icc 1 R, a d * r d n) ^ 2 ≤
      A ^ 2 * (N * (R * (1 + Real.log R) ^ 2) + 29 * (R : ℝ) ^ 3 * (1 + Real.log (2 * R)) ^ 2) := by
  have hexp : ∀ n, (∑ d ∈ Icc 1 R, a d * r d n) ^ 2 =
      ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, a d * a e * ((r d n * r e n : ℤ) : ℝ) := by
    intro n; rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    push_cast; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ d ∈ Icc 1 R, ∑ n ∈ range N, ∑ e ∈ Icc 1 R, a d * a e * ((r d n * r e n : ℤ) : ℝ) =
      ∑ e ∈ Icc 1 R, a d * a e * ((S d e N : ℤ) : ℝ) := by
    intro d _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [S, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hswap]
  have hA : ∀ d ∈ Icc 1 R, 0 ≤ A := fun d hd => (abs_nonneg _).trans (ha d hd)
  have hterm : ∀ d ∈ Icc 1 R, ∀ e ∈ Icc 1 R, a d * a e * ((S d e N : ℤ) : ℝ) ≤
      A ^ 2 * (N * ((Nat.gcd d e : ℝ) ^ 2 / (d * e)) + (11 * d + 6 * Bw d (d + e))) := by
    intro d hd e he
    have hb := abs_S_le (mem_Icc.1 hd).1 (mem_Icc.1 he).1 N
    have had := ha d hd; have hae := ha e he
    have hA0 := hA d hd
    calc a d * a e * ((S d e N : ℤ) : ℝ) ≤ |a d * a e * ((S d e N : ℤ) : ℝ)| := le_abs_self _
      _ = |a d| * |a e| * |((S d e N : ℤ) : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ A * A * (N * ((Nat.gcd d e : ℝ) ^ 2 / (d * e)) + (11 * d + 6 * Bw d (d + e))) :=
          mul_le_mul (mul_le_mul had hae (abs_nonneg _) hA0) hb (abs_nonneg _) (mul_nonneg hA0 hA0)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hterm d hd e he
  refine hsum.trans ?_
  have hN : (0 : ℝ) ≤ N := by positivity
  calc ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
        A ^ 2 * (N * ((Nat.gcd d e : ℝ) ^ 2 / (d * e)) + (11 * d + 6 * Bw d (d + e)))
      = A ^ 2 * (N * ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, (Nat.gcd d e : ℝ) ^ 2 / (d * e) +
          ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, (11 * (d : ℝ) + 6 * Bw d (d + e))) := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (gram_sum_le R) hN) (total_err_le R)) (sq_nonneg A)

section SmallSectorFourier
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- **Small-divisor sector up to `R = N^{2/3}`, unconditional, no large sieve**:
`∑_{n<N} (∑_{d≤R} μ(d) log d · r_d(n))² ≤ log²R·(N·R(1+log R)² + 29·R³(1+log 2R)²)`. -/
theorem small_sector_fourier (R N : ℕ) :
    ∑ n ∈ range N, (∑ d ∈ Icc 1 R, (μ d : ℝ) * Real.log d * r d n) ^ 2 ≤
      Real.log R ^ 2 * (N * (R * (1 + Real.log R) ^ 2) +
        29 * (R : ℝ) ^ 3 * (1 + Real.log (2 * R)) ^ 2) := by
  apply energy_fourier R N (fun d => (μ d : ℝ) * Real.log d) (Real.log R)
  intro d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.1 hd).1
  have hdR : (d : ℝ) ≤ R := by exact_mod_cast (mem_Icc.1 hd).2
  have hl0 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hlR : Real.log d ≤ Real.log R := Real.log_le_log (by linarith) hdR
  have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  rw [abs_mul, abs_of_nonneg hl0]
  calc |(μ d : ℝ)| * Real.log d ≤ 1 * Real.log d := mul_le_mul_of_nonneg_right hm hl0
    _ ≤ Real.log R := by linarith

end SmallSectorFourier


end VortexIdeas.MobiusResonanceV1

#print axioms VortexIdeas.MobiusResonanceV1.pair_bound_fourier
#print axioms VortexIdeas.MobiusResonanceV1.total_err_le
#print axioms VortexIdeas.MobiusResonanceV1.energy_fourier
#print axioms VortexIdeas.MobiusResonanceV1.small_sector_fourier

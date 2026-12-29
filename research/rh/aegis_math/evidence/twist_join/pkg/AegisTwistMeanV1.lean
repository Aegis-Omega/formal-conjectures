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

import AegisTwistPairsV1
import AegisTwistStripV1

/-!
# An interval mean square with two independent coefficient bounds

For a coefficient vector a, even with no cutoff or Gaussian shape, the cost is
Cε (X A² + B²), where A controls the half-power envelope and B the
three-halves-power envelope. We specialize only after summing in d.
The mass of the integral is estimated in ℓ² directly, without counting a
separate exceptional set at every ordinate.
-/

noncomputable section
open Real Complex MeasureTheory Nat Filter
open scoped NumberTheorySymbols
namespace AegisOmega.TwistBox
open AegisOmega.Twist Finset

def signAt (d n : ℕ) : ℂ := J(-d | ordCompl[2] n)

lemma sign_bound (d n : ℕ) : ‖signAt d n‖ ≤ 1 := symbol_bound _ _

lemma cross (d : ℕ) (m n : ℕ+) :
    signAt d m * star (signAt d n) = signAt d (m*n) := by
  unfold signAt
  rw [ordCompl_mul, jacobiSym.mul_right' _ (ordCompl_pos 2 m.ne_zero).ne'
    (ordCompl_pos 2 n.ne_zero).ne', star_intCast, Int.cast_mul]

lemma envelope {a : ℕ+ → ℂ} {A t : ℝ} (h : ∀ m : ℕ+, ‖a m‖ ≤ A * (m:ℝ) ^ (-t))
    (m n : ℕ+) : ‖a m‖ * ‖a n‖ ≤ A ^ 2 * ((m:ℝ) * n) ^ (-t) := by
  apply (mul_le_mul (h m) (h n) (norm_nonneg _) ((norm_nonneg _).trans (h m))).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity), sq]
  ring

def crossTerm (a : ℕ+ → ℂ) (X : ℕ) (p : ℕ+ × ℕ+) : ℂ :=
  a p.1 * star (a p.2) * ∑ d ∈ Ioc 0 X, signAt d ((p.1:ℕ) * p.2)

set_option maxHeartbeats 1200000 in
lemma square_expansion {b : ℕ+ → ℂ} {S : ℂ} (h : HasSum b S) :
    HasSum (fun p : ℕ+ × ℕ+ ↦ b p.1 * star (b p.2)) (S * star S) := by
  have hb : Summable (fun p : ℕ+ × ℕ+ ↦ b p.1 * (star b) p.2) :=
    summable_mul_of_summable_norm (f := b) (g := star b) h.summable.norm h.summable.star.norm
  exact h.mul (g := star b) h.star hb

set_option maxHeartbeats 1200000 in
lemma expansion (a : ℕ+ → ℂ) (X : ℕ) (F : ℕ → ℂ)
    (hf : ∀ d, HasSum (fun n : ℕ+ ↦ a n * signAt d n) (F d)) :
    HasSum (crossTerm a X) (∑ d ∈ Ioc 0 X, F d * star (F d)) := by
  let w (d : ℕ) (p : ℕ+ × ℕ+) := a p.1 * signAt d p.1 * star (a p.2 * signAt d p.2)
  have hd (d : ℕ) : HasSum (w d) (F d * star (F d)) :=
    square_expansion (b := fun n : ℕ+ ↦ a n * signAt d n) (hf d)
  have he : crossTerm a X = fun p ↦ ∑ d ∈ Ioc 0 X, w d p := by
    funext p
    rw [crossTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [w]
    rw [star_mul', ← cross d p.1 p.2]
    ring
  rw [he]
  exact hasSum_sum fun d _ ↦ hd d

theorem interval_second_moment {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℕ+ → ℂ) (F : ℕ → ℂ) (A B : ℝ),
    (∀ m : ℕ+, ‖a m‖ ≤ A * (m:ℝ) ^ (-(1/2 + e))) →
    (∀ m : ℕ+, ‖a m‖ ≤ B * (m:ℝ) ^ (-(3/2 + e))) →
    (∀ d, HasSum (fun n : ℕ+ ↦ a n * signAt d n) (F d)) →
    ∀ X : ℕ, ∑ d ∈ Ioc 0 X, ‖F d‖ ^ 2 ≤ C * (X * A ^ 2 + B ^ 2) := by
  obtain ⟨D,hD,hpos,hdiag⟩ := diagonal_majorant (a := 1/2 + e) (by linarith)
  let K := 2 * (1 + (e/2)⁻¹)
  let z (n : ℕ+) := (n:ℝ) ^ (-1 - e/2)
  let G (p : ℕ+ × ℕ+) := D p + K * (z p.1 * z p.2)
  have hz : Summable (fun n ↦ ‖z n‖) :=
    summable_pnat_iff_summable_nat.mpr (summable_nat_rpow.mpr (by linarith)).norm
  have hG : Summable G := hD.add ((summable_mul_of_summable_norm hz hz).mul_left _)
  have hk : 0 ≤ K := by unfold K; positivity
  have hGpos (p : ℕ+ × ℕ+) : 0 ≤ G p :=
    add_nonneg (hpos _) (by unfold z; positivity)
  refine ⟨∑' p, G p, tsum_nonneg hGpos, ?_⟩
  intro a F A B hA hB hf X
  have hbound (p : ℕ+ × ℕ+) :
      ‖crossTerm a X p‖ ≤ G p * (X * A ^ 2 + B ^ 2) := by
    obtain ⟨m,n⟩ := p
    rw [crossTerm, norm_mul, norm_mul, norm_star]
    dsimp only
    by_cases hs : IsSquare (ordCompl[2] (m*n : ℕ))
    · have hc : ‖∑ d ∈ Ioc 0 X, signAt d (m*n)‖ ≤ (X : ℝ) := by
        simpa using norm_sum_le_of_le (Ioc 0 X) (fun d _ ↦ sign_bound d (m*n))
      have ha := (envelope hA m n).trans
        (mul_le_mul_of_nonneg_left (hdiag m n hs) (sq_nonneg A))
      apply (mul_le_mul ha hc (norm_nonneg _) (mul_nonneg (sq_nonneg A) (hpos _))).trans
      rw [show A ^ 2 * D (m,n) * X = D (m,n) * (X * A ^ 2) by ring]
      exact mul_le_mul (le_add_of_nonneg_right (by unfold z; positivity))
        (le_add_of_nonneg_right (sq_nonneg _)) (by positivity) (hGpos _)
    · have hcorr := offdiag_power (half_pos he) (Nat.mul_ne_zero m.ne_zero n.ne_zero) hs X
      rw [Nat.cast_mul] at hcorr
      have heq : B ^ 2 * ((m:ℝ) * n) ^ (-(3/2 + e)) *
          (K * ((m:ℝ) * n) ^ (1/2 + e/2)) = K * (z m * z n) * B ^ 2 := by
        dsimp only [z]
        rw [← Real.mul_rpow (by positivity : 0 ≤ (m:ℝ)) (by positivity : 0 ≤ (n:ℝ))]
        rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity : 0 < (m:ℝ) * n),
          show -(3 / 2 + e) + (1 / 2 + e / 2) = -1 - e / 2 by ring]
        ring
      apply (mul_le_mul (envelope hB m n) hcorr (norm_nonneg _) (by positivity)).trans
      rw [heq]
      exact mul_le_mul (le_add_of_nonneg_left (hpos _)) (le_add_of_nonneg_left (by positivity))
        (sq_nonneg _) (hGpos _)
  have hn := (expansion a X F hf).norm_le_of_bounded (hG.hasSum.mul_right _) hbound
  apply le_trans _ hn
  simp_rw [star_def, mul_conj']
  exact_mod_cast le_norm_self _

variable {c : ℕ → ℂ} {t T : ℝ} {j : Fin 2}

def jac (c : ℕ → ℂ) (d n : ℕ) : ℂ := c n * signAt d n

lemma jac_bound (hc : ∀ n, ‖c n‖ ≤ 1) (d n : ℕ) : ‖jac c d n‖ ≤ 1 := by
  rw [jac, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (sign_bound d n)).trans (hc n)

def packet (j : Fin 2) (c : ℕ → ℂ) (t : ℝ) (n : ℕ+) : ℂ :=
  (√t : ℂ) * (c n * (gaussianMonomial j (n * t) : ℂ))

lemma packet_hasSum (hc : ∀ n, ‖c n‖ ≤ 1) (ht : 0 < t) (d : ℕ) :
    HasSum (fun n : ℕ+ ↦ packet j c t n * signAt d n) (thetaSeries j (jac c d) t) := by
  have h := (summable_and_norm_gaussianTheta_le (j := j) (jac_bound hc d) ht).1.hasSum
  have hw : (fun n : ℕ+ ↦ packet j c t n * signAt d n) = fun n : ℕ+ ↦
      (√t:ℂ) * (jac c d n * (gaussianMonomial j (n*t):ℂ)) := by
    funext n
    dsimp only [packet, jac]
    ring
  rw [hw]
  exact h.mul_left (√t:ℂ)

def gCost (a : ℝ) := 3 * Real.exp (a * Real.log a)

lemma pointwise {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ‖gaussianMonomial j t‖ ≤ gCost a * t ^ (-a) := by
  have hlog := Real.log_le_self (div_pos ht ha).le
  rw [Real.log_div ht.ne' ha.ne', le_div_iff₀ ha] at hlog
  apply (norm_gaussianMonomial_le ht.le).trans
  rw [gCost, mul_assoc, Real.rpow_def_of_pos ht, ← Real.exp_nat_mul, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by push_cast; nlinarith)) (by norm_num)

lemma packet_bound (hc : ∀ n, ‖c n‖ ≤ 1) (ht : 0 < t) {a : ℝ} (ha : 0 < a) (m : ℕ+) :
    ‖packet j c t m‖ ≤ gCost a * t ^ (1/2-a) * (m:ℝ) ^ (-a) := by
  rw [packet, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
    norm_mul, Complex.norm_real]
  have h := pointwise (j := j) ha (by positivity : 0 < (m:ℝ) * t)
  calc
    _ ≤ √t * (gCost a * ((m:ℝ)*t)^(-a)) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) (hc m)).trans h) (sqrt_nonneg _)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) ht.le, Real.sqrt_eq_rpow, sub_eq_add_neg,
        Real.rpow_add ht]
      ring

/-- The range T² and the length 1/t are balanced only here. -/
theorem theta_second_moment {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 2) (c : ℕ → ℂ), (∀ n, ‖c n‖ ≤ 1) →
      ∀ T > (0:ℝ), ∀ t > T⁻¹, ∑ d ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖thetaSeries j (jac c d) t‖ ^ 2
        ≤ C * (T * t ^ (-e)) ^ 2 := by
  obtain ⟨C,hp,h⟩ := interval_second_moment he
  let A := gCost (1/2 + e)
  let B := gCost (3/2 + e)
  refine ⟨C * (A^2+B^2), by positivity, ?_⟩
  intro j c hc T hT t ht
  have ht0 := (inv_pos.mpr hT).trans ht
  have h₁ : ∀ m : ℕ+, ‖packet j c t m‖ ≤ A * t^(-e) * (m:ℝ) ^ (-(1/2 + e)) := by
    intro m
    simpa only [show 1 / 2 - (1 / 2 + e) = -e by ring] using
      packet_bound (j := j) hc ht0 (a := 1/2 + e) (by linarith) m
  have h₂ : ∀ m : ℕ+, ‖packet j c t m‖ ≤ B * (t⁻¹ * t^(-e)) * (m:ℝ) ^ (-(3/2 + e)) := by
    intro m
    simpa only [show 1 / 2 - (3 / 2 + e) = -1 + -e by ring, Real.rpow_add ht0,
      Real.rpow_neg_one] using packet_bound (j := j) hc ht0 (a := 3/2 + e) (by linarith) m
  apply (h _ _ _ _ h₁ h₂ (packet_hasSum hc ht0) _).trans
  have hinv : t⁻¹ ≤ T := (inv_le_comm₀ ht0 hT).mpr ht.le
  have hf := Nat.floor_le (sq_nonneg T)
  apply le_trans (b := C * (T^2 * (A * t ^ (-e)) ^ 2 + (B * (T * t ^ (-e))) ^ 2))
  · have hB : 0 ≤ B := by dsimp [B,gCost]; positivity
    gcongr
  · exact le_of_eq (by ring)

#print axioms interval_second_moment

/-- Duality estimate for any test vector, fixed before integration.
In particular that vector can be the vector of total masses itself. -/
theorem mass_dual {e : ℝ} (he : 0 < e) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (j : Fin 2) (c : ℕ → ℂ), (∀ n, ‖c n‖ ≤ 1) →
      ∀ T > (0:ℝ), ∀ w : ℕ → ℝ,
        ∑ d ∈ Ioc 0 ⌊T ^ 2⌋₊, w d * mass j (jac c d) T ≤
          √(∑ d ∈ Ioc 0 ⌊T ^ 2⌋₊, w d ^ 2) * (D * T ^ (1+e)) := by
  obtain ⟨C,hC,h⟩ := theta_second_moment he
  refine ⟨√C / e, by positivity, ?_⟩
  intro j c hc T hT w
  let S := Ioc 0 ⌊T ^ 2⌋₊
  let L := √(∑ d ∈ S, w d ^ 2)
  let f (d : ℕ) (u : ℝ) := w d * (‖thetaSeries j (jac c d) u‖ / u)
  have hf (d : ℕ) : IntegrableOn (f d) (Set.Ioi T⁻¹) :=
    (integrableOn_norm_thetaSeries_div (jac_bound hc d) (inv_pos.mpr hT)).const_mul (w d)
  have hi : IntegrableOn (fun u : ℝ ↦ u ^ (-e-1)) (Set.Ioi T⁻¹) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr hT)
  have hpoint (u : ℝ) (hu : T⁻¹ < u) :
      ∑ d ∈ S, f d u ≤ L * (√C * T) * u ^ (-e-1) := by
    have hp := (inv_pos.mpr hT).trans hu
    have hs : √(∑ d ∈ S, ‖thetaSeries j (jac c d) u‖ ^ 2) ≤ √C * (T * u ^ (-e)) := by
      apply (Real.sqrt_le_sqrt (h j c hc T hT u hu)).trans_eq
      rw [Real.sqrt_mul hC, Real.sqrt_sq (by positivity)]
    have hl : 0 ≤ L := Real.sqrt_nonneg _
    simp_rw [f, ← mul_div_assoc, ← Finset.sum_div]
    apply (div_le_div_of_nonneg_right (Real.sum_mul_le_sqrt_mul_sqrt S w
      (fun d ↦ ‖thetaSeries j (jac c d) u‖)) hp.le).trans
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hl) hp.le).trans_eq
    rw [Real.rpow_sub_one hp.ne']
    ring
  have hsum (d : ℕ) : w d * mass j (jac c d) T = ∫ u in Set.Ioi T⁻¹, f d u := by
    rw [mass, ← integral_const_mul]
  simp_rw [hsum]
  rw [← integral_finsetSum _ (fun d _ ↦ hf d)]
  apply (setIntegral_mono_on (integrable_finsetSum S (fun d _ ↦ hf d))
    (hi.const_mul (L * (√C * T))) measurableSet_Ioi hpoint).trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr hT)]
  change _ = L * (√C / e * T ^ (1+e))
  simp [field, Real.inv_rpow hT.le, Real.rpow_neg hT.le, Real.rpow_add hT]

theorem mass_second_moment {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 2) (c : ℕ → ℂ), (∀ n, ‖c n‖ ≤ 1) →
      ∀ T > (0:ℝ), ∑ d ∈ Ioc 0 ⌊T ^ 2⌋₊, mass j (jac c d) T ^ 2
        ≤ C * T ^ (2 + 2*e) := by
  obtain ⟨D,_,h⟩ := mass_dual he
  refine ⟨D ^ 2, by positivity, ?_⟩
  intro j c hc T hT
  let S := ∑ d ∈ Ioc 0 ⌊T ^ 2⌋₊, mass j (jac c d) T ^ 2
  have hS : 0 ≤ S := sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hh : S ≤ √S * (D * T ^ (1 + e)) := by
    simpa only [S,sq] using h j c hc T hT (fun d ↦ mass j (jac c d) T)
  change S ≤ _
  rcases hS.eq_or_lt with hz|hp
  · rw [← hz]; positivity
  have hb := le_of_mul_le_mul_left ((Real.mul_self_sqrt hS).trans_le hh) (Real.sqrt_pos.mpr hp)
  apply ((Real.sq_sqrt hS).symm.trans_le
    (pow_le_pow_left₀ (sqrt_nonneg _) hb 2)).trans_eq
  rw [mul_pow, ← Real.rpow_mul_natCast hT.le]
  congr 2
  push_cast
  ring

lemma mob_jac (c : ℕ → ℂ) (d : ℕ) : mob (jac c d) = jac (mob c) d := by
  funext n
  simp only [mob,jac,mul_right_comm (c n) (signAt d n)]

theorem energy_mean {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 2) (c : ℕ → ℂ), (∀ n, ‖c n‖ ≤ 1) →
      ∀ T > (0:ℝ), ∑ d ∈ Ioc 0 ⌊T ^ 2⌋₊, energy j (jac c d) T
        ≤ C * T ^ (2 + 2*e) := by
  obtain ⟨C,hC,h⟩ := mass_second_moment he
  refine ⟨C+C, by positivity, ?_⟩
  intro j c hc T hT
  simp only [energy, mob_jac, sum_add_distrib, add_mul]
  exact add_le_add (h j c hc T hT) (h j (mob c) (norm_mul_moebius_le_one hc) T hT)

#print axioms energy_mean

end AegisOmega.TwistBox
end

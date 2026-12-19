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

import MbrPeriodicShells

/-!
# MBR 8.12: sharp shifted discrepancy and energy
The previous module and its theorem statements are unchanged.  This extension
uses the one-sided floor error to remove the factor two from the shifted bound.
-/

namespace VortexIdeas.MbrPeriodic
open Finset
open ArithmeticFunction

private theorem sum_Ioc_add_shift (f : ℕ → ℝ) (b L : ℕ) :
    ∑ d ∈ Ioc b (b + L), f d = ∑ i ∈ range L, f (b + 1 + i) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : Ioc b (b + (L + 1)) = insert (b + L + 1) (Ioc b (b + L)) := by
      ext d
      simp only [mem_Ioc, mem_insert]
      omega
    have hn : b + L + 1 ∉ Ioc b (b + L) := by
      simp only [mem_Ioc]
      omega
    rw [hs, Finset.sum_insert hn, Finset.sum_range_succ, ih]
    rw [show b + L + 1 = b + 1 + L by omega, add_comm]

private theorem sum_Ioc_shift (f : ℕ → ℝ) (b c : ℕ) :
    ∑ d ∈ Ioc b c, f d = ∑ i ∈ range (c - b), f (b + 1 + i) := by
  by_cases h : b ≤ c
  · have he : b + (c - b) = c := by omega
    simpa only [he] using sum_Ioc_add_shift f b (c - b)
  · have hz : Ioc b c = ∅ := by
      ext d
      simp [mem_Ioc] <;> omega
    rw [hz, Nat.sub_eq_zero_of_le (by omega : c ≤ b)]
    simp


/-- Each floor error lies in [-1,0]; the difference loses at most one. -/
theorem shifted_div_floor_gap (b L m : ℕ) (hm : 0 < m) :
    |(((b + L) / m : ℕ) : ℝ) - ((b / m : ℕ) : ℝ) - (L : ℝ) / m| ≤ 1 := by
  have hb := div_floor_gap b m hm
  have hp := div_floor_gap (b + L) m hm
  have hb0 : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / m := Nat.cast_div_le
  have hp0 : (((b + L) / m : ℕ) : ℝ) ≤ ((b + L : ℕ) : ℝ) / m := Nat.cast_div_le
  rw [Nat.cast_add, add_div] at hp hp0
  rw [abs_le] at hb hp ⊢
  constructor <;> linarith only [hb.1, hb.2, hp.1, hp.2, hb0, hp0]

/-- The l1 discrepancy bound is uniform over shifted intervals, without doubling. -/
theorem multiples_shifted_sum_dev {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (m : ι → ℕ) (hm : ∀ i ∈ s, 0 < m i) (b L : ℕ) :
    |∑ d ∈ Ioc b (b + L), ∑ i ∈ s, (if m i ∣ d then c i else 0) -
        L * ∑ i ∈ s, c i / m i| ≤ ∑ i ∈ s, |c i| := by
  have hcnt0 (N : ℕ) (i : ι) :
      ∑ d ∈ Ioc 0 N, (if m i ∣ d then c i else 0) = c i * ((N / m i : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]
  have hu : Ioc 0 (b + L) = Ioc 0 b ∪ Ioc b (b + L) := by
    ext d
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 b) (Ioc b (b + L)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d h1 h2
    simp only [mem_Ioc] at h1 h2
    omega
  have hcnt : ∀ i ∈ s, ∑ d ∈ Ioc b (b + L), (if m i ∣ d then c i else 0) =
      c i * ((((b + L) / m i : ℕ) : ℝ) - ((b / m i : ℕ) : ℝ)) := by
    intro i _
    have hs : ∑ d ∈ Ioc 0 (b + L), (if m i ∣ d then c i else 0) =
        (∑ d ∈ Ioc 0 b, (if m i ∣ d then c i else 0)) +
        ∑ d ∈ Ioc b (b + L), (if m i ∣ d then c i else 0) := by
      rw [hu, Finset.sum_union hd]
    rw [hcnt0, hcnt0] at hs
    calc _ = c i * (((b + L) / m i : ℕ) : ℝ) - c i * ((b / m i : ℕ) : ℝ) := by
          linarith only [hs]
      _ = _ := by ring
  rw [Finset.sum_comm, Finset.sum_congr rfl hcnt, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ s, (c i * ((((b + L) / m i : ℕ) : ℝ) - ((b / m i : ℕ) : ℝ)) -
      L * (c i / m i))| ≤ ∑ i ∈ s, |c i * ((((b + L) / m i : ℕ) : ℝ) -
      ((b / m i : ℕ) : ℝ)) - L * (c i / m i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |c i| := by
      refine Finset.sum_le_sum fun i hi => ?_
      have he : c i * ((((b + L) / m i : ℕ) : ℝ) - ((b / m i : ℕ) : ℝ)) -
          L * (c i / m i) = c i * ((((b + L) / m i : ℕ) : ℝ) -
          ((b / m i : ℕ) : ℝ) - (L : ℝ) / m i) := by ring
      rw [he, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (shifted_div_floor_gap b L (m i) (hm i hi))

/-- The paper correction in REZULTATI §8.14: U^2, not 2 U^2. -/
theorem ff1_shifted_partial_dev_sharp (U b L : ℕ) :
    |∑ i ∈ range L, ff1Centered U (b + 1 + i)| ≤ (U : ℝ) ^ 2 := by
  rw [← sum_Ioc_add_shift (ff1Centered U) b L]
  have hcenter : (∑ d ∈ Ioc b (b + L), ff1Centered U d) =
      (∑ d ∈ Ioc b (b + L), ∑ p ∈ Icc 1 U ×ˢ Icc 1 U,
        (if p.1 * p.2 ∣ d then ((moebius p.1 * moebius p.2 : ℤ) : ℝ) else 0)) -
        L * ∑ p ∈ Icc 1 U ×ˢ Icc 1 U, ((moebius p.1 * moebius p.2 : ℤ) : ℝ) /
          ((p.1 * p.2 : ℕ) : ℝ) := by
    simp only [ff1Centered, ff1Value, ff1Mean, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Ioc, show b + L - b = L by omega, nsmul_eq_mul]
  rw [hcenter]
  have hpos : ∀ p ∈ Icc 1 U ×ˢ Icc 1 U, 0 < p.1 * p.2 := by
    intro p hp
    simp only [mem_product, mem_Icc] at hp
    exact Nat.mul_pos (by omega) (by omega)
  have key := multiples_shifted_sum_dev (Icc 1 U ×ˢ Icc 1 U) (fun p => ((moebius p.1 * moebius p.2 : ℤ) : ℝ))
    (fun p => p.1 * p.2) hpos b L
  refine le_trans key ?_
  have h1 : ∀ p ∈ Icc 1 U ×ˢ Icc 1 U, |((moebius p.1 * moebius p.2 : ℤ) : ℝ)| ≤ 1 := by
    intro p _
    rw [← Int.cast_abs, abs_mul]
    have ha := abs_moebius_le_one (n := p.1)
    have hb := abs_moebius_le_one (n := p.2)
    have : |moebius p.1| * |moebius p.2| ≤ 1 := by
      calc |moebius p.1| * |moebius p.2| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    have h2 : ((|moebius p.1| * |moebius p.2| : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := Int.cast_le.mpr this
    simpa using h2
  calc ∑ p ∈ Icc 1 U ×ˢ Icc 1 U, |((moebius p.1 * moebius p.2 : ℤ) : ℝ)| ≤ ∑ p ∈ Icc 1 U ×ˢ Icc 1 U, (1 : ℝ) :=
        Finset.sum_le_sum h1
    _ = (U : ℝ) ^ 2 := by
      rw [Finset.sum_const, card_product, Nat.card_Icc, nsmul_eq_mul, mul_one]
      push_cast; ring


/-- Abel on an arbitrary clipped shell, including the empty case. -/
theorem ff1_interval_abel_sharp (U b c : ℕ) (g : ℕ → ℝ) (G : ℝ)
    (hG0 : 0 ≤ G) (hG : ∀ d ∈ Ioc b c, |g d| ≤ G) :
    |∑ d ∈ Ioc b c, g d * ff1Centered U d| ≤
      (U : ℝ) ^ 2 * (G + sectorVariation g b c) := by
  by_cases hbc : b < c
  · have ha := abel_bound (fun i => g (b + 1 + i))
      (fun i => ff1Centered U (b + 1 + i)) (c - b) ((U : ℝ) ^ 2)
      (fun k _ => ff1_shifted_partial_dev_sharp U b k)
    have hlast : b + 1 + (c - b - 1) = c := by omega
    have hv : (∑ i ∈ range (c - b - 1),
        |g (b + 1 + (i + 1)) - g (b + 1 + i)|) = sectorVariation g b c := by
      unfold sectorVariation
      rw [sum_Ioc_shift, show c - 1 - b = c - b - 1 by omega] <;>
        (apply Finset.sum_congr rfl; intro i _; congr 2 <;> omega)
    change |∑ i ∈ range (c - b), g (b + 1 + i) * ff1Centered U (b + 1 + i)| ≤
      (U : ℝ) ^ 2 * (|g (b + 1 + (c - b - 1))| +
        ∑ i ∈ range (c - b - 1), |g (b + 1 + (i + 1)) - g (b + 1 + i)|) at ha
    rw [hlast, hv] at ha
    rw [sum_Ioc_shift]
    exact ha.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hG c (mem_Ioc.mpr ⟨hbc, le_rfl⟩)) le_rfl) (by positivity))
  · have he : Ioc b c = ∅ := by
      ext d
      simp [mem_Ioc] <;> omega
    rw [he, Finset.sum_empty, abs_zero]
    exact mul_nonneg (by positivity) (add_nonneg hG0 (sectorVariation_nonneg g b c))

/-- Abel on an actual quotient shell, with its local variation. -/
theorem ff1_shell_abel_sharp (U n lo hi k : ℕ) (g : ℕ → ℝ) (G : ℝ)
    (hG0 : 0 ≤ G) (hG : ∀ d ∈ Ioc lo hi, |g d| ≤ G) :
    |∑ d ∈ Ioc (shellLo n lo k) (shellHi n hi k), g d * ff1Centered U d| ≤
      (U : ℝ) ^ 2 * (G + sectorVariation g (shellLo n lo k) (shellHi n hi k)) := by
  apply ff1_interval_abel_sharp U _ _ g G hG0
  intro d hd
  exact hG d ((mem_shell_iff n lo hi k d).1 hd).1

/-- Pointwise bound; each actual shell contributes one endpoint term and
its share of the total variation, with no decorrelation assumption. -/
theorem recentredTypeI_pointwise_sharp (U n lo hi : ℕ) (g : ℕ → ℝ) (G : ℝ)
    (hG0 : 0 ≤ G) (hG : ∀ d ∈ Ioc lo hi, |g d| ≤ G) :
    |recentredTypeI U n lo hi g| ≤
      (U : ℝ) ^ 2 * ((shellCount n lo : ℝ) * G + sectorVariation g lo hi) := by
  rw [recentredTypeI, abs_neg, centeredWave_shell_identity]
  calc |∑ k ∈ range (shellCount n lo), (-1 : ℝ) ^ k *
        ∑ d ∈ Ioc (shellLo n lo k) (shellHi n hi k), g d * ff1Centered U d|
      ≤ ∑ k ∈ range (shellCount n lo), |(-1 : ℝ) ^ k *
        ∑ d ∈ Ioc (shellLo n lo k) (shellHi n hi k), g d * ff1Centered U d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (shellCount n lo), (U : ℝ) ^ 2 *
        (G + sectorVariation g (shellLo n lo k) (shellHi n hi k)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        (show |∑ d ∈ Ioc (shellLo n lo k) (shellHi n hi k), g d * ff1Centered U d| ≤
          (U : ℝ) ^ 2 * (G + sectorVariation g (shellLo n lo k) (shellHi n hi k)) from
          ff1_shell_abel_sharp U n lo hi k g G hG0 hG)
    _ = (U : ℝ) ^ 2 * ((shellCount n lo : ℝ) * G +
        ∑ k ∈ range (shellCount n lo), sectorVariation g (shellLo n lo k) (shellHi n hi k)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (shell_variations_le n lo hi g)) (by positivity)

theorem recentredTypeI_energy_bound_sharp (U X lo hi : ℕ) (g : ℕ → ℝ) (G V : ℝ)
    (hlo : 0 < lo) (hG0 : 0 ≤ G) (hG : ∀ d ∈ Ioc lo hi, |g d| ≤ G)
    (hV : sectorVariation g lo hi ≤ V) :
    recentredTypeIEnergy U X lo hi g ≤
      (X : ℝ) * ((U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2) * G + V)) ^ 2 := by
  unfold recentredTypeIEnergy
  let B : ℝ := (U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2) * G + V)
  change ∑ n ∈ Ico X (2 * X), recentredTypeI U n lo hi g ^ 2 ≤ (X : ℝ) * B ^ 2
  calc ∑ n ∈ Ico X (2 * X), recentredTypeI U n lo hi g ^ 2
      ≤ ∑ _n ∈ Ico X (2 * X), B ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hp : |recentredTypeI U n lo hi g| ≤ B :=
          (recentredTypeI_pointwise_sharp U n lo hi g G hG0 hG).trans
            (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_right (shellCount_window_le n X lo hlo hn) hG0) hV)
              (by positivity))
        calc recentredTypeI U n lo hi g ^ 2 = |recentredTypeI U n lo hi g| ^ 2 := (sq_abs _).symm
          _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp 2
    _ = _ := by
      rw [Finset.sum_const, Nat.card_Ico, show 2 * X - X = X by omega, nsmul_eq_mul]

/-- Explicit power-scale bound.  The weight hypotheses are visible, and do
not assert cancellation of mu or introduce a hidden analytic assumption. -/
theorem recentredTypeI_energy_power_sharp (U X lo hi : ℕ) (g : ℕ → ℝ) (A G : ℝ)
    (hlo : 0 < lo) (hloX : lo ≤ 2 * X) (hA : 0 ≤ A) (hG0 : 0 ≤ G)
    (hG : ∀ d ∈ Ioc lo hi, |g d| ≤ G)
    (hV : sectorVariation g lo hi ≤ A * G) :
    recentredTypeIEnergy U X lo hi g ≤
      (6 + 2 * A) ^ 2 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 * G ^ 2 / (lo : ℝ) ^ 2 := by
  have hpos : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo
  have hx : (0 : ℝ) ≤ (X : ℝ) := by positivity
  have hle : (lo : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hloX
  have hratio : (1 : ℝ) ≤ 2 * ((X : ℝ) / (lo : ℝ)) := by
    calc (1 : ℝ) ≤ 2 * (X : ℝ) / (lo : ℝ) :=
          (le_div_iff₀ hpos).2 (by simpa using hle)
      _ = _ := by ring
  have hc : 2 * (X : ℝ) / (lo : ℝ) + 2 + A ≤
      (6 + 2 * A) * ((X : ℝ) / (lo : ℝ)) := by
    calc 2 * (X : ℝ) / (lo : ℝ) + 2 + A =
        2 * ((X : ℝ) / (lo : ℝ)) + 2 + A := by ring
      _ ≤ _ := by
        have hA' := mul_nonneg hA (sub_nonneg.mpr hratio)
        nlinarith only [hratio, hA']
  have hB : (U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2) * G + A * G) ≤
      (6 + 2 * A) * (U : ℝ) ^ 2 * ((X : ℝ) / (lo : ℝ)) * G := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hG0)
      (show 0 ≤ (U : ℝ) ^ 2 by positivity)
    calc
      _ = (U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2 + A) * G) := by ring
      _ ≤ (U : ℝ) ^ 2 * (((6 + 2 * A) * ((X : ℝ) / (lo : ℝ))) * G) := h
      _ = _ := by ring
  have hB0 : 0 ≤ (U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2) * G + A * G) := by positivity
  calc recentredTypeIEnergy U X lo hi g
      ≤ (X : ℝ) * ((U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2) * G + A * G)) ^ 2 :=
        recentredTypeI_energy_bound_sharp U X lo hi g G (A * G) hlo hG0 hG hV
    _ ≤ (X : ℝ) * ((6 + 2 * A) * (U : ℝ) ^ 2 * ((X : ℝ) / (lo : ℝ)) * G) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB 2) hx
    _ = _ := by field_simp [ne_of_gt hpos] <;> ring

private theorem log_abs_le_twice {X d : ℕ} (hX : 2 ≤ X) (hd1 : 1 ≤ d) (hdle : d ≤ 2 * X) :
    |Real.log (d : ℝ)| ≤ 2 * Real.log (X : ℝ) := by
  have hXR : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdR : (d : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hdle
  have hpow : (d : ℝ) ≤ (X : ℝ) ^ 2 := by
    have hmul := mul_nonneg (show 0 ≤ (X : ℝ) by positivity) (sub_nonneg.mpr hXR)
    nlinarith only [hdR, hmul]
  rw [abs_of_nonneg (Real.log_nonneg hd1R)]
  calc Real.log (d : ℝ) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by linarith) hpow
    _ = _ := by rw [Real.log_pow] <;> norm_num

theorem recentredTypeI_energy_log_sharp (U X lo hi : ℕ) (w : ℕ → ℝ) (A : ℝ)
    (hX : 2 ≤ X) (hlo : 0 < lo) (hloX : lo ≤ 2 * X) (hhi : hi ≤ 2 * X)
    (hA : 0 ≤ A) (hw : ∀ d ∈ Ioc lo hi, |w d| ≤ 1)
    (hV : sectorVariation (fun d => Real.log (d : ℝ) * w d) lo hi ≤
      A * (2 * Real.log (X : ℝ))) :
    recentredTypeIEnergy U X lo hi (fun d => Real.log (d : ℝ) * w d) ≤
      (12 + 4 * A) ^ 2 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2 / (lo : ℝ) ^ 2 := by
  have hXR : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hG0 : 0 ≤ 2 * Real.log (X : ℝ) := by
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hg : ∀ d ∈ Ioc lo hi, |Real.log (d : ℝ) * w d| ≤ 2 * Real.log (X : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := by have := (mem_Ioc.mp hd).1; omega
    have hdle : d ≤ 2 * X := (mem_Ioc.mp hd).2.trans hhi
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw d hd)).trans
      (log_abs_le_twice hX hd1 hdle)
  calc recentredTypeIEnergy U X lo hi (fun d => Real.log (d : ℝ) * w d)
      ≤ (6 + 2 * A) ^ 2 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 *
          (2 * Real.log (X : ℝ)) ^ 2 / (lo : ℝ) ^ 2 :=
        recentredTypeI_energy_power_sharp U X lo hi _ A _ hlo hloX hA hG0 hg hV
    _ = _ := by ring

/-- In particular a bounded bump with discrete total variation at most two
(e.g. one increasing ramp and one decreasing ramp) gives the explicit C=576.
This theorem does not claim that a particular floating-point implementation
of a bump has been formally verified. -/
theorem recentredTypeI_energy_bump_sharp (U X lo hi : ℕ) (w : ℕ → ℝ)
    (hX : 2 ≤ X) (hlo : 0 < lo) (hloX : lo ≤ 2 * X) (hhi : hi ≤ 2 * X)
    (hw : ∀ d ∈ Ioc lo hi, |w d| ≤ 1) (hTV : sectorVariation w lo hi ≤ 2) :
    recentredTypeIEnergy U X lo hi (fun d => Real.log (d : ℝ) * w d) ≤
      576 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2 / (lo : ℝ) ^ 2 := by
  have hXR : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hG : 0 ≤ 2 * Real.log (X : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  have hV : sectorVariation (fun d => Real.log (d : ℝ) * w d) lo hi ≤
      (3 : ℝ) * (2 * Real.log (X : ℝ)) := by
    calc _ ≤ (2 * Real.log (X : ℝ)) * sectorVariation w lo hi + 2 * Real.log (X : ℝ) :=
          log_mul_variation_le X lo hi w hX hhi hw
      _ ≤ (2 * Real.log (X : ℝ)) * 2 + 2 * Real.log (X : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hTV hG) le_rfl
      _ = _ := by ring
  simpa only [show (12 + 4 * (3 : ℝ)) ^ 2 = 576 by norm_num] using
    recentredTypeI_energy_log_sharp U X lo hi w 3 hX hlo hloX hhi (by norm_num) hw hV


#print axioms shifted_div_floor_gap
#print axioms multiples_shifted_sum_dev
#print axioms ff1_shifted_partial_dev_sharp
#print axioms ff1_interval_abel_sharp
#print axioms ff1_shell_abel_sharp
#print axioms recentredTypeI_pointwise_sharp
#print axioms recentredTypeI_energy_bound_sharp
#print axioms recentredTypeI_energy_power_sharp
#print axioms recentredTypeI_energy_log_sharp
#print axioms recentredTypeI_energy_bump_sharp

end VortexIdeas.MbrPeriodic

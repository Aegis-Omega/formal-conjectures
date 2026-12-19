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

import MbrPeriodic
import VortexMobiusResonanceV1

/-!
# MBR 8.12: shifted Abel bounds and the recentred Type I energy

The coefficient of I' is the negative of `ff1Centered`.  All indices are
natural numbers; the sector is (lo, hi], the time window is [X, 2X),
and the k = 0 shell is (n, infinity), clipped at hi.
No assertion about Type II, RH or a zero-free region is made here.
-/

namespace VortexIdeas.MbrPeriodic
open Finset
open ArithmeticFunction

noncomputable def ff1Value (U d : ℕ) : ℝ :=
  ∑ p ∈ Icc 1 U ×ˢ Icc 1 U,
    if p.1 * p.2 ∣ d then ((moebius p.1 * moebius p.2 : ℤ) : ℝ) else 0

noncomputable def ff1Mean (U : ℕ) : ℝ :=
  ∑ p ∈ Icc 1 U ×ˢ Icc 1 U,
    ((moebius p.1 * moebius p.2 : ℤ) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ)

noncomputable def ff1Centered (U d : ℕ) : ℝ := ff1Value U d - ff1Mean U

/-- The mean is exactly the square m_U^2, not an independent parameter. -/
theorem ff1Mean_eq_square (U : ℕ) :
    ff1Mean U = (∑ a ∈ Icc 1 U, (moebius a : ℝ) / (a : ℝ)) ^ 2 := by
  unfold ff1Mean
  rw [Finset.sum_product, pow_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Int.cast_mul, Nat.cast_mul, div_mul_div_comm]

/-- Reindex the half-open integer interval without introducing a d = 0 term. -/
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

/-- The original prefix bound, expressed using the actual centred coefficient. -/
theorem ff1_centered_prefix (U N : ℕ) :
    |∑ d ∈ Ioc 0 N, ff1Centered U d| ≤ (U : ℝ) ^ 2 := by
  simpa only [ff1Centered, ff1Value, ff1Mean, Finset.sum_sub_distrib,
    Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] using
    ff1_partial_dev U N

/-- Difference of two prefixes: a uniform 2 U^2 bound at every offset. -/
theorem ff1_shifted_partial_dev (U b L : ℕ) :
    |∑ i ∈ range L, ff1Centered U (b + 1 + i)| ≤ 2 * (U : ℝ) ^ 2 := by
  have hu : Ioc 0 (b + L) = Ioc 0 b ∪ Ioc b (b + L) := by
    ext d
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 b) (Ioc b (b + L)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd he
    simp only [mem_Ioc] at hd he
    omega
  have hs : ∑ d ∈ Ioc 0 (b + L), ff1Centered U d =
      (∑ d ∈ Ioc 0 b, ff1Centered U d) +
      ∑ d ∈ Ioc b (b + L), ff1Centered U d := by
    rw [hu, Finset.sum_union hd]
  have he : (∑ i ∈ range L, ff1Centered U (b + 1 + i)) =
      (∑ d ∈ Ioc 0 (b + L), ff1Centered U d) -
      ∑ d ∈ Ioc 0 b, ff1Centered U d := by
    rw [← sum_Ioc_add_shift (ff1Centered U) b L]
    linarith only [hs]
  rw [he]
  calc |(∑ d ∈ Ioc 0 (b + L), ff1Centered U d) -
          ∑ d ∈ Ioc 0 b, ff1Centered U d|
      ≤ |∑ d ∈ Ioc 0 (b + L), ff1Centered U d| +
          |∑ d ∈ Ioc 0 b, ff1Centered U d| := abs_sub _ _
    _ ≤ (U : ℝ) ^ 2 + (U : ℝ) ^ 2 :=
      add_le_add (ff1_centered_prefix U (b + L)) (ff1_centered_prefix U b)
    _ = 2 * (U : ℝ) ^ 2 := by ring

/-- Variation along adjacent pairs *inside* (b,c]; no boundary is counted twice. -/
noncomputable def sectorVariation (g : ℕ → ℝ) (b c : ℕ) : ℝ :=
  ∑ d ∈ Ioc b (c - 1), |g (d + 1) - g d|

theorem sectorVariation_nonneg (g : ℕ → ℝ) (b c : ℕ) :
    0 ≤ sectorVariation g b c :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Abel on an arbitrary clipped shell, including the empty case. -/
theorem ff1_interval_abel (U b c : ℕ) (g : ℕ → ℝ) (G : ℝ)
    (hG0 : 0 ≤ G) (hG : ∀ d ∈ Ioc b c, |g d| ≤ G) :
    |∑ d ∈ Ioc b c, g d * ff1Centered U d| ≤
      2 * (U : ℝ) ^ 2 * (G + sectorVariation g b c) := by
  by_cases hbc : b < c
  · have ha := abel_bound (fun i => g (b + 1 + i))
      (fun i => ff1Centered U (b + 1 + i)) (c - b) (2 * (U : ℝ) ^ 2)
      (fun k _ => ff1_shifted_partial_dev U b k)
    have hlast : b + 1 + (c - b - 1) = c := by omega
    have hv : (∑ i ∈ range (c - b - 1),
        |g (b + 1 + (i + 1)) - g (b + 1 + i)|) = sectorVariation g b c := by
      unfold sectorVariation
      rw [sum_Ioc_shift, show c - 1 - b = c - b - 1 by omega] <;>
        (apply Finset.sum_congr rfl; intro i _; congr 2 <;> omega)
    change |∑ i ∈ range (c - b), g (b + 1 + i) * ff1Centered U (b + 1 + i)| ≤
      2 * (U : ℝ) ^ 2 * (|g (b + 1 + (c - b - 1))| +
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

/-- Elementary quotient facts; no real-floor coercions needed. -/
private theorem quotient_upper (n d : ℕ) (hd : 0 < d) :
    n < (n / d + 1) * d := by
  have hr := Nat.mod_lt n hd
  calc n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
    _ < d * (n / d) + d := by omega
    _ = (n / d + 1) * d := by ring

private theorem le_quotient_iff {n d k : ℕ} (hd : 0 < d) :
    k ≤ n / d ↔ k * d ≤ n := by
  constructor
  · intro h
    exact (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self n d)
  · intro h
    by_contra! hh
    have hh' : n / d + 1 ≤ k := by omega
    have hm := Nat.mul_le_mul_right d hh'
    exact (not_le_of_gt (quotient_upper n d hd)) (hm.trans h)

private theorem quotient_antitone {n a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    n / b ≤ n / a := by
  apply (le_quotient_iff (n := n) (d := a) (k := n / b) ha).2
  exact (Nat.mul_le_mul_left _ hab).trans (Nat.div_mul_le_self n b)

private theorem quotient_eq_shell {n d k : ℕ} (hd : 0 < d) :
    n / d = k ↔ n / (k + 1) < d ∧ (k = 0 ∨ d ≤ n / k) := by
  have hl : n / d < k + 1 ↔ n / (k + 1) < d := by
    have h1 := le_quotient_iff (n := n) (d := d) (k := k + 1) hd
    have h2 := le_quotient_iff (n := n) (d := k + 1) (k := d) (by omega)
    rw [Nat.mul_comm d (k + 1)] at h2
    omega
  have hu : k ≤ n / d ↔ k = 0 ∨ d ≤ n / k := by
    by_cases hk : k = 0
    · subst k
      simp
    · have h1 := le_quotient_iff (n := n) (d := d) (k := k) hd
      have h2 := le_quotient_iff (n := n) (d := k) (k := d) (by omega)
      rw [Nat.mul_comm d k] at h2
      omega
  omega

/-- The k=0 shell has no upper quotient endpoint; clip it directly at hi. -/
def shellLo (n lo k : ℕ) : ℕ := max lo (n / (k + 1))
def shellHi (n hi k : ℕ) : ℕ := if k = 0 then hi else min hi (n / k)

theorem mem_shell_iff (n lo hi k d : ℕ) :
    d ∈ Ioc (shellLo n lo k) (shellHi n hi k) ↔
      d ∈ Ioc lo hi ∧ n / d = k := by
  by_cases hd : 0 < d
  · simp only [shellLo, shellHi, mem_Ioc, max_lt_iff, quotient_eq_shell hd]
    by_cases hk : k = 0 <;> simp [hk, le_min_iff] <;> tauto
  · have hz : d = 0 := by omega
    subst d
    simp [shellLo, mem_Ioc]

private theorem shell_eq_filter (n lo hi k : ℕ) :
    Ioc (shellLo n lo k) (shellHi n hi k) =
      (Ioc lo hi).filter (fun d => n / d = k) := by
  ext d
  rw [mem_shell_iff, mem_filter]

/-- All nonempty shells are indexed in this range (even if some indices are skipped). -/
def shellCount (n lo : ℕ) : ℕ := n / (lo + 1) + 1

private theorem quotient_mem_shellCount {n lo d : ℕ} (hd : lo < d) :
    n / d ∈ range (shellCount n lo) := by
  have h := quotient_antitone (n := n) (a := lo + 1) (b := d) (by omega) (by omega)
  exact mem_range.mpr (by unfold shellCount; omega)

/-- Abel on an actual quotient shell, with its local variation. -/
theorem ff1_shell_abel (U n lo hi k : ℕ) (g : ℕ → ℝ) (G : ℝ)
    (hG0 : 0 ≤ G) (hG : ∀ d ∈ Ioc lo hi, |g d| ≤ G) :
    |∑ d ∈ Ioc (shellLo n lo k) (shellHi n hi k), g d * ff1Centered U d| ≤
      2 * (U : ℝ) ^ 2 * (G + sectorVariation g (shellLo n lo k) (shellHi n hi k)) := by
  apply ff1_interval_abel U _ _ g G hG0
  intro d hd
  exact hG d ((mem_shell_iff n lo hi k d).1 hd).1

/-- Exact identity with the square wave already used in MBR. -/
noncomputable def centeredWave (U n lo hi : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Ioc lo hi, (g d * ff1Centered U d) *
    (VortexIdeas.MobiusResonanceV1.r d n : ℝ)

noncomputable def recentredTypeI (U n lo hi : ℕ) (g : ℕ → ℝ) : ℝ :=
  -centeredWave U n lo hi g

theorem centeredWave_shell_identity (U n lo hi : ℕ) (g : ℕ → ℝ) :
    centeredWave U n lo hi g =
      ∑ k ∈ range (shellCount n lo), (-1 : ℝ) ^ k *
        ∑ d ∈ Ioc (shellLo n lo k) (shellHi n hi k), g d * ff1Centered U d := by
  unfold centeredWave
  simp_rw [shell_eq_filter, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hm := quotient_mem_shellCount (n := n) (mem_Ioc.mp hd).1
  rw [Finset.sum_eq_single (n / d)]
  · simp [VortexIdeas.MobiusResonanceV1.r, mul_comm]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hn
    exact (hn hm).elim

/-- The interior edge set of a shell is exactly the set where both adjacent
integers belong to that same shell.  This also handles empty and singleton shells. -/
private theorem shell_edges_eq_filter (n lo hi k : ℕ) :
    Ioc (shellLo n lo k) (shellHi n hi k - 1) =
      (Ioc lo (hi - 1)).filter (fun d => n / d = k ∧ n / (d + 1) = k) := by
  ext d
  rw [mem_filter]
  constructor
  · intro hd
    obtain ⟨hb, hc⟩ := mem_Ioc.mp hd
    have hdc : d + 1 ≤ shellHi n hi k := by
      -- The truncated subtraction case c=0 cannot contain d>shellLo.
      omega
    have h1 := (mem_shell_iff n lo hi k d).1 (mem_Ioc.mpr ⟨hb, by omega⟩)
    have h2 := (mem_shell_iff n lo hi k (d + 1)).1 (mem_Ioc.mpr ⟨by omega, hdc⟩)
    exact ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h1.1).1, by have := (mem_Ioc.mp h2.1).2; omega⟩,
      h1.2, h2.2⟩
  · rintro ⟨hd, hk, hk'⟩
    obtain ⟨hb, hc⟩ := mem_Ioc.mp hd
    have h1 := (mem_shell_iff n lo hi k d).2 ⟨mem_Ioc.mpr ⟨hb, by omega⟩, hk⟩
    have h2 := (mem_shell_iff n lo hi k (d + 1)).2 ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hk'⟩
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp h1).1, by have := (mem_Ioc.mp h2).2; omega⟩

/-- Sum of local variations cannot exceed the sector variation: a given
interior edge is counted either once or not at all. -/
theorem shell_variations_le (n lo hi : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ range (shellCount n lo), sectorVariation g (shellLo n lo k) (shellHi n hi k) ≤
      sectorVariation g lo hi := by
  unfold sectorVariation
  simp_rw [shell_edges_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d hd => ?_
  have hm := quotient_mem_shellCount (n := n) (mem_Ioc.mp hd).1
  rw [Finset.sum_eq_single (n / d)]
  · by_cases h : n / (d + 1) = n / d
    · simp [h]
    · simp [h, abs_nonneg]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hn
    exact (hn hm).elim

/-- Pointwise bound; each actual shell contributes one endpoint term and
its share of the total variation, with no decorrelation assumption. -/
theorem recentredTypeI_pointwise (U n lo hi : ℕ) (g : ℕ → ℝ) (G : ℝ)
    (hG0 : 0 ≤ G) (hG : ∀ d ∈ Ioc lo hi, |g d| ≤ G) :
    |recentredTypeI U n lo hi g| ≤
      2 * (U : ℝ) ^ 2 * ((shellCount n lo : ℝ) * G + sectorVariation g lo hi) := by
  rw [recentredTypeI, abs_neg, centeredWave_shell_identity]
  calc |∑ k ∈ range (shellCount n lo), (-1 : ℝ) ^ k *
        ∑ d ∈ Ioc (shellLo n lo k) (shellHi n hi k), g d * ff1Centered U d|
      ≤ ∑ k ∈ range (shellCount n lo), |(-1 : ℝ) ^ k *
        ∑ d ∈ Ioc (shellLo n lo k) (shellHi n hi k), g d * ff1Centered U d| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (shellCount n lo), 2 * (U : ℝ) ^ 2 *
        (G + sectorVariation g (shellLo n lo k) (shellHi n hi k)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        (show |∑ d ∈ Ioc (shellLo n lo k) (shellHi n hi k), g d * ff1Centered U d| ≤
          2 * (U : ℝ) ^ 2 * (G + sectorVariation g (shellLo n lo k) (shellHi n hi k)) from
          ff1_shell_abel U n lo hi k g G hG0 hG)
    _ = 2 * (U : ℝ) ^ 2 * ((shellCount n lo : ℝ) * G +
        ∑ k ∈ range (shellCount n lo), sectorVariation g (shellLo n lo k) (shellHi n hi k)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (shell_variations_le n lo hi g)) (by positivity)

/-- Uniform shell count on the exact window [X, 2X). -/
theorem shellCount_window_le (n X lo : ℕ) (hlo : 0 < lo) (hn : n ∈ Ico X (2 * X)) :
    (shellCount n lo : ℝ) ≤ 2 * (X : ℝ) / (lo : ℝ) + 2 := by
  have h1 := quotient_antitone (n := n) (a := lo) (b := lo + 1) hlo (by omega)
  have h2 : ((n / (lo + 1) : ℕ) : ℝ) ≤ ((n / lo : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : ((n / lo : ℕ) : ℝ) ≤ (n : ℝ) / (lo : ℝ) := Nat.cast_div_le
  have hn' : n ≤ 2 * X := (mem_Ico.mp hn).2.le
  have hnR : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn'
  have h4 := div_le_div_of_nonneg_right hnR (show (0 : ℝ) ≤ (lo : ℝ) by positivity)
  unfold shellCount
  push_cast
  linarith only [h2, h3, h4]

/-- This is the energy of the recentred Type I component, not the energy of mu. -/
noncomputable def recentredTypeIEnergy (U X lo hi : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Ico X (2 * X), recentredTypeI U n lo hi g ^ 2

theorem recentredTypeI_energy_bound (U X lo hi : ℕ) (g : ℕ → ℝ) (G V : ℝ)
    (hlo : 0 < lo) (hG0 : 0 ≤ G) (hG : ∀ d ∈ Ioc lo hi, |g d| ≤ G)
    (hV : sectorVariation g lo hi ≤ V) :
    recentredTypeIEnergy U X lo hi g ≤
      (X : ℝ) * (2 * (U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2) * G + V)) ^ 2 := by
  unfold recentredTypeIEnergy
  let B : ℝ := 2 * (U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2) * G + V)
  change ∑ n ∈ Ico X (2 * X), recentredTypeI U n lo hi g ^ 2 ≤ (X : ℝ) * B ^ 2
  calc ∑ n ∈ Ico X (2 * X), recentredTypeI U n lo hi g ^ 2
      ≤ ∑ _n ∈ Ico X (2 * X), B ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hp : |recentredTypeI U n lo hi g| ≤ B :=
          (recentredTypeI_pointwise U n lo hi g G hG0 hG).trans
            (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_right (shellCount_window_le n X lo hlo hn) hG0) hV)
              (by positivity))
        calc recentredTypeI U n lo hi g ^ 2 = |recentredTypeI U n lo hi g| ^ 2 := (sq_abs _).symm
          _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp 2
    _ = _ := by
      rw [Finset.sum_const, Nat.card_Ico, show 2 * X - X = X by omega, nsmul_eq_mul]

/-- Explicit power-scale bound.  The weight hypotheses are visible, and do
not assert cancellation of mu or introduce a hidden analytic assumption. -/
theorem recentredTypeI_energy_power (U X lo hi : ℕ) (g : ℕ → ℝ) (A G : ℝ)
    (hlo : 0 < lo) (hloX : lo ≤ 2 * X) (hA : 0 ≤ A) (hG0 : 0 ≤ G)
    (hG : ∀ d ∈ Ioc lo hi, |g d| ≤ G)
    (hV : sectorVariation g lo hi ≤ A * G) :
    recentredTypeIEnergy U X lo hi g ≤
      (12 + 4 * A) ^ 2 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 * G ^ 2 / (lo : ℝ) ^ 2 := by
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
  have hB : 2 * (U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2) * G + A * G) ≤
      (12 + 4 * A) * (U : ℝ) ^ 2 * ((X : ℝ) / (lo : ℝ)) * G := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hG0)
      (show 0 ≤ 2 * (U : ℝ) ^ 2 by positivity)
    calc
      _ = 2 * (U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2 + A) * G) := by ring
      _ ≤ 2 * (U : ℝ) ^ 2 * (((6 + 2 * A) * ((X : ℝ) / (lo : ℝ))) * G) := h
      _ = _ := by ring
  have hB0 : 0 ≤ 2 * (U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2) * G + A * G) := by positivity
  calc recentredTypeIEnergy U X lo hi g
      ≤ (X : ℝ) * (2 * (U : ℝ) ^ 2 * ((2 * (X : ℝ) / (lo : ℝ) + 2) * G + A * G)) ^ 2 :=
        recentredTypeI_energy_bound U X lo hi g G (A * G) hlo hG0 hG hV
    _ ≤ (X : ℝ) * ((12 + 4 * A) * (U : ℝ) ^ 2 * ((X : ℝ) / (lo : ℝ)) * G) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0 hB 2) hx
    _ = _ := by field_simp [ne_of_gt hpos] <;> ring

/-- A common bound on log(d) over the original sector. -/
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

private theorem sum_range_telescope (f : ℕ → ℝ) (a L : ℕ) :
    ∑ i ∈ range L, (f (a + i + 1) - f (a + i)) = f (a + L) - f a := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    change f (a + L) - f a + (f (a + L + 1) - f (a + L)) = _
    ring

/-- The log weight is monotone, so its variation telescopes. -/
private theorem log_variation_le (X lo hi : ℕ) (hX : 2 ≤ X) (hhi : hi ≤ 2 * X) :
    sectorVariation (fun d => Real.log (d : ℝ)) lo hi ≤ 2 * Real.log (X : ℝ) := by
  have hXR : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hG : 0 ≤ 2 * Real.log (X : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
  by_cases h : lo < hi
  · have he : sectorVariation (fun d => Real.log (d : ℝ)) lo hi =
        Real.log (hi : ℝ) - Real.log ((lo + 1 : ℕ) : ℝ) := by
      unfold sectorVariation
      calc ∑ d ∈ Ioc lo (hi - 1), |Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)|
          = ∑ d ∈ Ioc lo (hi - 1), (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdpos : 0 < d := by have := (mem_Ioc.mp hd).1; omega
            have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
            rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hdR (by exact_mod_cast (Nat.le_succ d))))]
        _ = _ := by
          rw [sum_Ioc_shift, sum_range_telescope (fun d => Real.log (d : ℝ)) (lo + 1) (hi - 1 - lo),
            show lo + 1 + (hi - 1 - lo) = hi by omega]
    have h1 : (1 : ℝ) ≤ ((lo + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ lo + 1 by omega)
    rw [he]
    exact (sub_le_self _ (Real.log_nonneg h1)).trans
      ((le_abs_self _).trans (log_abs_le_twice hX (by omega) hhi))
  · have hz : Ioc lo (hi - 1) = ∅ := by
      ext d
      simp [mem_Ioc] <;> omega
    simpa [sectorVariation, hz] using hG

/-- Product variation: bounded amplitude and bounded variation of the bump
suffice, without importing any analytic or asymptotic hypothesis. -/
theorem log_mul_variation_le (X lo hi : ℕ) (w : ℕ → ℝ) (hX : 2 ≤ X) (hhi : hi ≤ 2 * X)
    (hw : ∀ d ∈ Ioc lo hi, |w d| ≤ 1) :
    sectorVariation (fun d => Real.log (d : ℝ) * w d) lo hi ≤
      (2 * Real.log (X : ℝ)) * sectorVariation w lo hi + 2 * Real.log (X : ℝ) := by
  unfold sectorVariation
  calc ∑ d ∈ Ioc lo (hi - 1),
        |Real.log ((d + 1 : ℕ) : ℝ) * w (d + 1) - Real.log (d : ℝ) * w d|
      ≤ ∑ d ∈ Ioc lo (hi - 1),
          ((2 * Real.log (X : ℝ)) * |w (d + 1) - w d| +
          |Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)|) := by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨hb, hc⟩ := mem_Ioc.mp hd
        have h1 : d ∈ Ioc lo hi := mem_Ioc.mpr ⟨hb, by omega⟩
        have h2 : d + 1 ≤ 2 * X := by omega
        let a := Real.log ((d + 1 : ℕ) : ℝ)
        let b := Real.log (d : ℝ)
        change |a * w (d + 1) - b * w d| ≤
          (2 * Real.log (X : ℝ)) * |w (d + 1) - w d| + |a - b|
        calc |a * w (d + 1) - b * w d| =
            |a * (w (d + 1) - w d) + (a - b) * w d| := by congr 1; ring
          _ ≤ |a * (w (d + 1) - w d)| + |(a - b) * w d| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul, abs_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_right (log_abs_le_twice hX (by omega) h2) (abs_nonneg _))
              (mul_le_of_le_one_right (abs_nonneg _) (hw d h1))
    _ = (2 * Real.log (X : ℝ)) * (∑ d ∈ Ioc lo (hi - 1), |w (d + 1) - w d|) +
        ∑ d ∈ Ioc lo (hi - 1), |Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (log_variation_le X lo hi hX hhi)

/-- In the log-weighted sector, a bound on the variation of log(d)*w(d)
is the only remaining weight-specific input.  This gives log^2(X) rather
than log^2(2X), for X >= 2. -/
theorem recentredTypeI_energy_log (U X lo hi : ℕ) (w : ℕ → ℝ) (A : ℝ)
    (hX : 2 ≤ X) (hlo : 0 < lo) (hloX : lo ≤ 2 * X) (hhi : hi ≤ 2 * X)
    (hA : 0 ≤ A) (hw : ∀ d ∈ Ioc lo hi, |w d| ≤ 1)
    (hV : sectorVariation (fun d => Real.log (d : ℝ) * w d) lo hi ≤
      A * (2 * Real.log (X : ℝ))) :
    recentredTypeIEnergy U X lo hi (fun d => Real.log (d : ℝ) * w d) ≤
      (24 + 8 * A) ^ 2 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2 / (lo : ℝ) ^ 2 := by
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
      ≤ (12 + 4 * A) ^ 2 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 *
          (2 * Real.log (X : ℝ)) ^ 2 / (lo : ℝ) ^ 2 :=
        recentredTypeI_energy_power U X lo hi _ A _ hlo hloX hA hG0 hg hV
    _ = _ := by ring

/-- In particular a bounded bump with discrete total variation at most two
(e.g. one increasing ramp and one decreasing ramp) gives the explicit C=2304.
This theorem does not claim that a particular floating-point implementation
of a bump has been formally verified. -/
theorem recentredTypeI_energy_bump (U X lo hi : ℕ) (w : ℕ → ℝ)
    (hX : 2 ≤ X) (hlo : 0 < lo) (hloX : lo ≤ 2 * X) (hhi : hi ≤ 2 * X)
    (hw : ∀ d ∈ Ioc lo hi, |w d| ≤ 1) (hTV : sectorVariation w lo hi ≤ 2) :
    recentredTypeIEnergy U X lo hi (fun d => Real.log (d : ℝ) * w d) ≤
      2304 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2 / (lo : ℝ) ^ 2 := by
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
  simpa only [show (24 + 8 * (3 : ℝ)) ^ 2 = 2304 by norm_num] using
    recentredTypeI_energy_log U X lo hi w 3 hX hlo hloX hhi (by norm_num) hw hV

#print axioms ff1Mean_eq_square
#print axioms ff1_centered_prefix
#print axioms ff1_shifted_partial_dev
#print axioms ff1_interval_abel
#print axioms mem_shell_iff
#print axioms ff1_shell_abel
#print axioms centeredWave_shell_identity
#print axioms shell_variations_le
#print axioms shellCount_window_le
#print axioms recentredTypeI_pointwise
#print axioms recentredTypeI_energy_bound
#print axioms recentredTypeI_energy_power
#print axioms recentredTypeI_energy_log
#print axioms log_mul_variation_le
#print axioms recentredTypeI_energy_bump

end VortexIdeas.MbrPeriodic

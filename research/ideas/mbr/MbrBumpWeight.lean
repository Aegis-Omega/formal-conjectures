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

/-!
# MBR: the smooth sector weight of `scripts/vaughan/v4.py`

The weight is `w(d) = ρ(5 t(d)) · ρ(5 (1 - t(d)))`, where
`t(d) = (log d - log lo) / (log hi - log lo)` and `ρ = Real.smoothTransition`.
This is the formula of `bump` in `v4.py` (`0.2` written as `1/5`), with exact real arithmetic;
outside `0 < t < 1` one factor vanishes, as the explicit zero in `v4.py` does.

We prove `0 ≤ w ≤ 1` and that `w` is unimodal on `(lo, hi]` with an explicit peak once
`4 lo ≤ hi`. These are the hypotheses of `recentredTypeI_energy_unimodal_sharp`.
-/

namespace VortexIdeas.MbrPeriodic

open Finset

/-- Log-scale position of `y` in the sector `[lo, hi]`. -/
noncomputable def bumpPos (lo hi : ℕ) (y : ℝ) : ℝ :=
  (Real.log y - Real.log lo) / (Real.log hi - Real.log lo)

/-- The smooth weight of `v4.py`. -/
noncomputable def bumpWeight (lo hi : ℕ) (d : ℕ) : ℝ :=
  Real.smoothTransition (5 * bumpPos lo hi d) * Real.smoothTransition (5 * (1 - bumpPos lo hi d))

theorem bumpWeight_nonneg (lo hi d : ℕ) : 0 ≤ bumpWeight lo hi d :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem bumpWeight_le_one (lo hi d : ℕ) : bumpWeight lo hi d ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The peak `⌈lo^{4/5} hi^{1/5}⌉`. -/
noncomputable def bumpPeak (lo hi : ℕ) : ℕ :=
  ⌈(lo : ℝ) ^ ((4 : ℝ) / 5) * (hi : ℝ) ^ ((1 : ℝ) / 5)⌉₊

section Sector

variable {lo hi : ℕ} (hlo : 0 < lo) (hlh : lo < hi)
include hlo hlh

theorem log_gap_pos : 0 < Real.log hi - Real.log lo := by
  have : (lo : ℝ) < hi := by exact_mod_cast hlh
  have : (0 : ℝ) < lo := by exact_mod_cast hlo
  linarith [Real.log_lt_log this ‹(lo : ℝ) < hi›]

theorem bumpPos_mono {y y' : ℝ} (hy : 0 < y) (h : y ≤ y') : bumpPos lo hi y ≤ bumpPos lo hi y' := by
  unfold bumpPos
  exact div_le_div_of_nonneg_right (by linarith [Real.log_le_log hy h])
    (log_gap_pos hlo hlh).le

/-- Below the upper plateau the weight increases. -/
theorem bumpWeight_le_succ {d : ℕ} (hd : 0 < d) (h : bumpPos lo hi (d + 1 : ℕ) ≤ 4 / 5) :
    bumpWeight lo hi d ≤ bumpWeight lo hi (d + 1) := by
  have hmono : bumpPos lo hi d ≤ bumpPos lo hi (d + 1 : ℕ) :=
    bumpPos_mono hlo hlh (by exact_mod_cast hd) (by push_cast; linarith)
  have e1 : Real.smoothTransition (5 * (1 - bumpPos lo hi d)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have e2 : Real.smoothTransition (5 * (1 - bumpPos lo hi (d + 1 : ℕ))) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  unfold bumpWeight
  rw [e1, e2, mul_one, mul_one]
  exact Real.smoothTransition.monotone (by linarith)

/-- Above the lower plateau the weight decreases. -/
theorem bumpWeight_succ_le {d : ℕ} (hd : 0 < d) (h : 1 / 5 ≤ bumpPos lo hi d) :
    bumpWeight lo hi (d + 1) ≤ bumpWeight lo hi d := by
  have hmono : bumpPos lo hi d ≤ bumpPos lo hi (d + 1 : ℕ) :=
    bumpPos_mono hlo hlh (by exact_mod_cast hd) (by push_cast; linarith)
  have e1 : Real.smoothTransition (5 * bumpPos lo hi d) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have e2 : Real.smoothTransition (5 * bumpPos lo hi (d + 1 : ℕ)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  unfold bumpWeight
  rw [e1, e2, one_mul, one_mul]
  exact Real.smoothTransition.monotone (by linarith)

theorem bumpPos_bumpPeak (h4 : 4 * lo ≤ hi) :
    1 / 5 ≤ bumpPos lo hi (bumpPeak lo hi) ∧ bumpPos lo hi (bumpPeak lo hi) ≤ 4 / 5 := by
  have hl : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hh : (0 : ℝ) < hi := by exact_mod_cast (hlo.trans hlh)
  set x := (lo : ℝ) ^ ((4 : ℝ) / 5) * (hi : ℝ) ^ ((1 : ℝ) / 5) with hx
  have hxpos : 0 < x := mul_pos (Real.rpow_pos_of_pos hl _) (Real.rpow_pos_of_pos hh _)
  have hlogx : Real.log x = 4 / 5 * Real.log lo + 1 / 5 * Real.log hi := by
    rw [hx, Real.log_mul (Real.rpow_pos_of_pos hl _).ne' (Real.rpow_pos_of_pos hh _).ne',
      Real.log_rpow hl, Real.log_rpow hh]
  have hG := log_gap_pos hlo hlh
  have hposx : bumpPos lo hi x = 1 / 5 := by
    unfold bumpPos; rw [hlogx, div_eq_iff hG.ne']; ring
  have hm1 : x ≤ (bumpPeak lo hi : ℝ) := Nat.le_ceil x
  have hlo_le_x : (lo : ℝ) ≤ x := by
    have hlh' : (lo : ℝ) ≤ hi := by exact_mod_cast hlh.le
    calc (lo : ℝ) = (lo : ℝ) ^ ((4 : ℝ) / 5) * (lo : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_add hl]; norm_num
      _ ≤ x := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le hlh' (by norm_num))
          (Real.rpow_pos_of_pos hl _).le
  have hx1 : (1 : ℝ) ≤ x := le_trans (by exact_mod_cast hlo) hlo_le_x
  have hm2 : (bumpPeak lo hi : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one hxpos.le
    unfold bumpPeak; rw [← hx]; linarith
  refine ⟨hposx ▸ bumpPos_mono hlo hlh hxpos hm1, ?_⟩
  have h2x : bumpPos lo hi (2 * x) = 1 / 5 + Real.log 2 / (Real.log hi - Real.log lo) := by
    unfold bumpPos
    rw [Real.log_mul two_ne_zero hxpos.ne', hlogx]
    field_simp
    ring
  have hgap : 2 * Real.log 2 ≤ Real.log hi - Real.log lo := by
    rw [← Real.log_rpow two_pos, ← Real.log_div hh.ne' hl.ne']
    · apply Real.log_le_log (by positivity)
      rw [le_div_iff₀ hl]; norm_num
      exact_mod_cast h4
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have : Real.log 2 / (Real.log hi - Real.log lo) ≤ 1 / 2 := by
    rw [div_le_iff₀ hG]; linarith
  have hb := bumpPos_mono hlo hlh (lt_of_lt_of_le hxpos hm1) hm2
  linarith

theorem bumpPeak_mem (h4 : 4 * lo ≤ hi) : bumpPeak lo hi ∈ Ioc lo hi := by
  obtain ⟨h1, h2⟩ := bumpPos_bumpPeak hlo hlh h4
  have hG := log_gap_pos hlo hlh
  have hl : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hmpos : (0 : ℝ) < bumpPeak lo hi := by
    by_contra hc
    have : (bumpPeak lo hi : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    unfold bumpPos at h1; rw [this, Real.log_zero] at h1
    have : Real.log (lo : ℝ) ≥ 0 := Real.log_nonneg (by exact_mod_cast hlo)
    have : (0 - Real.log lo) / (Real.log hi - Real.log lo) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hG.le
    linarith
  unfold bumpPos at h1 h2
  rw [le_div_iff₀ hG] at h1
  rw [div_le_iff₀ hG] at h2
  refine mem_Ioc.mpr ⟨?_, ?_⟩
  · have : Real.log lo < Real.log (bumpPeak lo hi) := by linarith
    exact_mod_cast (Real.log_lt_log_iff hl hmpos).mp this
  · have : Real.log (bumpPeak lo hi) < Real.log hi := by linarith
    exact_mod_cast ((Real.log_lt_log_iff hmpos (by exact_mod_cast hlo.trans hlh)).mp this).le

/-- **The v4 weight is unimodal**, in the exact form used by
`recentredTypeI_energy_unimodal_sharp`. -/
theorem bumpWeight_unimodal (h4 : 4 * lo ≤ hi) :
    bumpPeak lo hi ∈ Ioc lo hi ∧
    (∀ d ∈ Ioc lo hi, 0 ≤ bumpWeight lo hi d ∧ bumpWeight lo hi d ≤ 1) ∧
    (∀ d ∈ Ioc lo (bumpPeak lo hi - 1), bumpWeight lo hi d ≤ bumpWeight lo hi (d + 1)) ∧
    (∀ d ∈ Ioc (bumpPeak lo hi - 1) (hi - 1), bumpWeight lo hi (d + 1) ≤ bumpWeight lo hi d) := by
  have hm := bumpPeak_mem hlo hlh h4
  obtain ⟨h1, h2⟩ := bumpPos_bumpPeak hlo hlh h4
  have hmpos : 0 < bumpPeak lo hi := lt_of_le_of_lt (Nat.zero_le lo) (mem_Ioc.mp hm).1
  refine ⟨hm, fun d _ ↦ ⟨bumpWeight_nonneg _ _ _, bumpWeight_le_one _ _ _⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Ioc.mp hd
    refine bumpWeight_le_succ hlo hlh (by omega) (le_trans ?_ h2)
    exact bumpPos_mono hlo hlh (by positivity) (by exact_mod_cast (by omega : d + 1 ≤ bumpPeak lo hi))
  · intro d hd
    obtain ⟨hd1, hd2⟩ := mem_Ioc.mp hd
    refine bumpWeight_succ_le hlo hlh (by omega) (le_trans h1 ?_)
    exact bumpPos_mono hlo hlh (by exact_mod_cast hmpos) (by exact_mod_cast (by omega : bumpPeak lo hi ≤ d))

end Sector

#print axioms bumpWeight_nonneg
#print axioms bumpWeight_le_one
#print axioms bumpPos_bumpPeak
#print axioms bumpPeak_mem
#print axioms bumpWeight_unimodal

end VortexIdeas.MbrPeriodic

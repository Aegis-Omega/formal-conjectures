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
import CvSOuterRowChunksL138V1

/-!
# The outer-row distance sum at `NP = 1500`, `KK = 360`

`outer_sum_le`: over the 721 low frequencies `|n| ≤ 360` and the 2280 outer rows `360 < |m| ≤ 1500`
(1 643 880 pairs), `∑ 1/(m − n)² ≤ 2 · 8430801890370 / 2^40 < 15.3356`. Each `1/d²` is rounded up to
`⌈2^40/d²⌉/2^40` (`inv_sq_le_U`); the inner sum over `n` is a window of 721 consecutive distances; the
two halves `m > 360`, `m < −360` agree by `(m, n) ↦ (−m, −n)`; the integer total is `decide +kernel`.
By Cauchy–Schwarz this is the Frobenius bound for the outer rows of `1/(m − n)` (not applied here).
Independent of the Gram scale and rounding of the 13/8 matrix. Not RH.
-/

open Finset

namespace AEGIS.CvSOuterRowSumL138V1

open AEGIS.CvSOuterRowChunksL138V1

theorem U_mul_ge {d : ℕ} (hd : 1 ≤ d) : 2 ^ 40 ≤ U d * (d * d) := by
  have hb : 0 < d * d := Nat.mul_pos hd hd
  have h1 := Nat.div_add_mod (2 ^ 40 + d * d - 1) (d * d)
  have h2 := Nat.mod_lt (2 ^ 40 + d * d - 1) hb
  unfold U
  rw [Nat.mul_comm]
  generalize (d * d) * ((2 ^ 40 + d * d - 1) / (d * d)) = t at h1 ⊢
  generalize (2 ^ 40 + d * d - 1) % (d * d) = r at h1 h2
  omega

theorem inv_sq_le_U {d : ℕ} (hd : 1 ≤ d) : (1 : ℝ) / (d : ℝ) ^ 2 ≤ (U d : ℝ) / 2 ^ 40 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have := U_mul_ge hd
  have h : ((2 ^ 40 : ℕ) : ℝ) ≤ ((U d * (d * d) : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at h
  nlinarith

theorem chunkSum_def (k : ℕ) : chunkSum k = ∑ i ∈ range 60, win (361 + (60 * k + i)) := rfl

theorem sum_chunks (m : ℕ) : ∑ i ∈ range (60 * m), win (361 + i) = ∑ k ∈ range m, chunkSum k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 60 * (m + 1) = 60 * m + 60 by ring, sum_range_add, ih, sum_range_succ chunkSum m, chunkSum_def m]

theorem total : ∑ i ∈ range 1140, win (361 + i) = 8430801890370 := by
  rw [show 1140 = 60 * 19 from rfl, sum_chunks]
  simp only [sum_range_succ, sum_range_zero, chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18]

/-- The inner sum over the low frequencies is one window. -/
theorem inner_le (m : ℕ) (hm : 361 ≤ m) :
    ∑ n ∈ Icc (-360 : ℤ) 360, (1 : ℝ) / (((m : ℤ) : ℝ) - n) ^ 2 ≤ (win m : ℝ) / 2 ^ 40 := by
  have e : ∑ n ∈ Icc (-360 : ℤ) 360, (1 : ℝ) / (((m : ℤ) : ℝ) - n) ^ 2 =
      ∑ j ∈ range 721, (1 : ℝ) / ((m - 360 + j : ℕ) : ℝ) ^ 2 := by
    refine sum_nbij' (fun n => (360 - n).toNat) (fun j => 360 - (j : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Icc] at hn; simp only [mem_range]; omega
    · intro j hj; simp only [mem_range] at hj; simp only [mem_Icc]; omega
    · intro n hn; simp only [mem_Icc] at hn; omega
    · intro j hj; simp only [mem_range] at hj; omega
    · intro n hn
      simp only [mem_Icc] at hn
      congr 2
      have h : ((m - 360 + (360 - n).toNat : ℕ) : ℤ) = (m : ℤ) - n := by omega
      have h' : ((m - 360 + (360 - n).toNat : ℕ) : ℝ) = (m : ℝ) - n := by exact_mod_cast h
      rw [h']; push_cast; ring
  rw [e, win, Nat.cast_sum, sum_div]
  exact sum_le_sum fun j _ => inv_sq_le_U (by omega)

/-- **The outer-row distance sum**, 1 643 880 pairs. -/
theorem outer_sum_le :
    ∑ n ∈ Icc (-360 : ℤ) 360, ∑ m ∈ (Icc (-1500 : ℤ) 1500).filter (fun m => 360 < |m|),
      (1 : ℝ) / ((m : ℝ) - n) ^ 2 ≤ 2 * 8430801890370 / 2 ^ 40 := by
  have hsplit : (Icc (-1500 : ℤ) 1500).filter (fun m => 360 < |m|) =
      Icc (361 : ℤ) 1500 ∪ Icc (-1500 : ℤ) (-361) := by
    ext m; simp only [mem_filter, mem_Icc, mem_union, lt_abs]; omega
  have hdisj : Disjoint (Icc (361 : ℤ) 1500) (Icc (-1500 : ℤ) (-361)) := by
    rw [disjoint_left]; intro m h1 h2; simp only [mem_Icc] at h1 h2; omega
  -- the half `m < −360` equals the half `m > 360`
  have hneg : ∑ n ∈ Icc (-360 : ℤ) 360, ∑ m ∈ Icc (-1500 : ℤ) (-361), (1 : ℝ) / ((m : ℝ) - n) ^ 2 =
      ∑ n ∈ Icc (-360 : ℤ) 360, ∑ m ∈ Icc (361 : ℤ) 1500, (1 : ℝ) / ((m : ℝ) - n) ^ 2 := by
    refine sum_nbij' (fun n => -n) (fun n => -n) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Icc] at hn ⊢; omega
    · intro n hn; simp only [mem_Icc] at hn ⊢; omega
    · intro n _; simp
    · intro n _; simp
    · intro n _
      refine sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_Icc] at hm ⊢; omega
      · intro m hm; simp only [mem_Icc] at hm ⊢; omega
      · intro m _; simp
      · intro m _; simp
      · intro m _; push_cast; ring
  -- the half `m > 360`
  have hpos : ∑ n ∈ Icc (-360 : ℤ) 360, ∑ m ∈ Icc (361 : ℤ) 1500, (1 : ℝ) / ((m : ℝ) - n) ^ 2 ≤
      8430801890370 / 2 ^ 40 := by
    rw [sum_comm]
    have e : ∑ m ∈ Icc (361 : ℤ) 1500, ∑ n ∈ Icc (-360 : ℤ) 360, (1 : ℝ) / ((m : ℝ) - n) ^ 2 =
        ∑ i ∈ range 1140, ∑ n ∈ Icc (-360 : ℤ) 360,
          (1 : ℝ) / ((((361 + i : ℕ) : ℤ) : ℝ) - n) ^ 2 := by
      refine sum_nbij' (fun m => (m - 361).toNat) (fun i => ((361 + i : ℕ) : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_Icc] at hm; simp only [mem_range]; omega
      · intro i hi; simp only [mem_range] at hi; simp only [mem_Icc]; omega
      · intro m hm; simp only [mem_Icc] at hm; omega
      · intro i _; omega
      · intro m hm
        simp only [mem_Icc] at hm
        have h : (((361 + (m - 361).toNat : ℕ) : ℤ)) = m := by omega
        rw [h]
    rw [e]
    calc _ ≤ ∑ i ∈ range 1140, (win (361 + i) : ℝ) / 2 ^ 40 :=
          sum_le_sum fun i _ => inner_le (361 + i) (by omega)
      _ = 8430801890370 / 2 ^ 40 := by
          rw [← sum_div, ← Nat.cast_sum, total]; norm_num
  rw [hsplit, sum_congr rfl fun n _ => sum_union hdisj, sum_add_distrib, hneg]
  linarith

/-- The 2280 outer rows `360 < |m| ≤ 1500`, as a named set. -/
noncomputable def outerRows : Finset ℤ := (Icc (-1500 : ℤ) 1500).filter (fun m => 360 < |m|)

theorem mem_outerRows {m : ℤ} : m ∈ outerRows ↔ (361 ≤ m ∧ m ≤ 1500) ∨ (-1500 ≤ m ∧ m ≤ -361) := by
  simp only [outerRows, mem_filter, mem_Icc, lt_abs]; omega

theorem outer_sum_le' :
    ∑ n ∈ Icc (-360 : ℤ) 360, ∑ m ∈ outerRows, (1 : ℝ) / ((m : ℝ) - n) ^ 2 ≤
      2 * 8430801890370 / 2 ^ 40 := outer_sum_le

/-- The constant is below `15.3356`. -/
theorem outer_const_lt : (2 * 8430801890370 / 2 ^ 40 : ℝ) < 153356 / 10000 := by norm_num

end AEGIS.CvSOuterRowSumL138V1

#print axioms AEGIS.CvSOuterRowSumL138V1.total
#print axioms AEGIS.CvSOuterRowSumL138V1.outer_sum_le
#print axioms AEGIS.CvSOuterRowSumL138V1.outer_const_lt
#print axioms AEGIS.CvSOuterRowSumL138V1.outer_sum_le'

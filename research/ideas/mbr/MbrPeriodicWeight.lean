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

import MbrPeriodicSharp

/-!
# MBR: discrete unimodal weights

One increasing and one decreasing ramp suffice for total variation at most two.
This is a statement about exact real-valued discrete weights, not a verification
of a floating-point implementation of a smooth bump.
-/

namespace VortexIdeas.MbrPeriodic
open Finset

private theorem weight_sum_Ioc_add_shift (f : ℕ → ℝ) (b L : ℕ) :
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

private theorem weight_sum_Ioc_shift (f : ℕ → ℝ) (b c : ℕ) (h : b ≤ c) :
    ∑ d ∈ Ioc b c, f d = ∑ i ∈ range (c - b), f (b + 1 + i) := by
  have he : b + (c - b) = c := by omega
  simpa only [he] using weight_sum_Ioc_add_shift f b (c - b)

private theorem weight_telescope_up (f : ℕ → ℝ) (a L : ℕ) :
    ∑ i ∈ range L, (f (a + i + 1) - f (a + i)) = f (a + L) - f a := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    change f (a + L) - f a + (f (a + L + 1) - f (a + L)) = _
    ring

private theorem weight_telescope_down (f : ℕ → ℝ) (a L : ℕ) :
    ∑ i ∈ range L, (f (a + i) - f (a + i + 1)) = f a - f (a + L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    change f a - f (a + L) + (f (a + L) - f (a + L + 1)) = _
    ring

theorem sectorVariation_of_increasing (w : ℕ → ℝ) (b c : ℕ) (hbc : b < c)
    (h : ∀ d ∈ Ioc b (c - 1), w d ≤ w (d + 1)) :
    sectorVariation w b c = w c - w (b + 1) := by
  unfold sectorVariation
  calc
    _ = ∑ d ∈ Ioc b (c - 1), (w (d + 1) - w d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (h d hd))]
    _ = _ := by
      rw [weight_sum_Ioc_shift _ _ _ (by omega), weight_telescope_up w (b + 1) (c - 1 - b),
        show b + 1 + (c - 1 - b) = c by omega]

theorem sectorVariation_of_decreasing (w : ℕ → ℝ) (b c : ℕ) (hbc : b < c)
    (h : ∀ d ∈ Ioc b (c - 1), w (d + 1) ≤ w d) :
    sectorVariation w b c = w (b + 1) - w c := by
  unfold sectorVariation
  calc
    _ = ∑ d ∈ Ioc b (c - 1), (w d - w (d + 1)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [abs_of_nonpos (sub_nonpos.mpr (h d hd))]
      ring
    _ = _ := by
      rw [weight_sum_Ioc_shift _ _ _ (by omega), weight_telescope_down w (b + 1) (c - 1 - b),
        show b + 1 + (c - 1 - b) = c by omega]

/-- The two subintervals share the peak, but no adjacent pair is counted twice. -/
theorem sectorVariation_split_peak (w : ℕ → ℝ) (lo hi m : ℕ) (hm : m ∈ Ioc lo hi) :
    sectorVariation w lo hi =
      sectorVariation w lo m + sectorVariation w (m - 1) hi := by
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hm
  have hu : Ioc lo (hi - 1) = Ioc lo (m - 1) ∪ Ioc (m - 1) (hi - 1) := by
    ext d
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc lo (m - 1)) (Ioc (m - 1) (hi - 1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d h1 h2
    simp only [mem_Ioc] at h1 h2
    omega
  unfold sectorVariation
  rw [hu, Finset.sum_union hd]

/-- Exact variation of a unimodal sequence in the original sector. -/
theorem sectorVariation_unimodal_eq (w : ℕ → ℝ) (lo hi m : ℕ) (hm : m ∈ Ioc lo hi)
    (hup : ∀ d ∈ Ioc lo (m - 1), w d ≤ w (d + 1))
    (hdown : ∀ d ∈ Ioc (m - 1) (hi - 1), w (d + 1) ≤ w d) :
    sectorVariation w lo hi = 2 * w m - w (lo + 1) - w hi := by
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hm
  rw [sectorVariation_split_peak w lo hi m hm,
    sectorVariation_of_increasing w lo m hl hup,
    sectorVariation_of_decreasing w (m - 1) hi (by omega) hdown,
    show m - 1 + 1 = m by omega]
  ring

theorem sectorVariation_unimodal_le_two (w : ℕ → ℝ) (lo hi m : ℕ) (hm : m ∈ Ioc lo hi)
    (hw : ∀ d ∈ Ioc lo hi, 0 ≤ w d ∧ w d ≤ 1)
    (hup : ∀ d ∈ Ioc lo (m - 1), w d ≤ w (d + 1))
    (hdown : ∀ d ∈ Ioc (m - 1) (hi - 1), w (d + 1) ≤ w d) :
    sectorVariation w lo hi ≤ 2 := by
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hm
  rw [sectorVariation_unimodal_eq w lo hi m hm hup hdown]
  have hfirst := hw (lo + 1) (mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hlast := hw hi (mem_Ioc.mpr ⟨by omega, le_rfl⟩)
  have hp := hw m hm
  linarith only [hfirst.1, hlast.1, hp.2]

/-- Discharge the variation hypothesis of the sharp finite energy theorem. -/
theorem recentredTypeI_energy_unimodal_sharp (U X lo hi m : ℕ) (w : ℕ → ℝ)
    (hX : 2 ≤ X) (hlo : 0 < lo) (hloX : lo ≤ 2 * X) (hhi : hi ≤ 2 * X)
    (hm : m ∈ Ioc lo hi)
    (hw : ∀ d ∈ Ioc lo hi, 0 ≤ w d ∧ w d ≤ 1)
    (hup : ∀ d ∈ Ioc lo (m - 1), w d ≤ w (d + 1))
    (hdown : ∀ d ∈ Ioc (m - 1) (hi - 1), w (d + 1) ≤ w d) :
    recentredTypeIEnergy U X lo hi (fun d => Real.log (d : ℝ) * w d) ≤
      576 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2 / (lo : ℝ) ^ 2 := by
  apply recentredTypeI_energy_bump_sharp U X lo hi w hX hlo hloX hhi
  · intro d hd
    rw [abs_of_nonneg (hw d hd).1]
    exact (hw d hd).2
  · exact sectorVariation_unimodal_le_two w lo hi m hm hw hup hdown

#print axioms sectorVariation_of_increasing
#print axioms sectorVariation_of_decreasing
#print axioms sectorVariation_split_peak
#print axioms sectorVariation_unimodal_eq
#print axioms sectorVariation_unimodal_le_two
#print axioms recentredTypeI_energy_unimodal_sharp

end VortexIdeas.MbrPeriodic

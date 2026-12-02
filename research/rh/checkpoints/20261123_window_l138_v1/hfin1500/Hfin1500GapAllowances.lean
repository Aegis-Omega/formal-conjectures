import Hfin1500GapComparison

open Finset
open AEGIS.CvSRelRowHarmV1
open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSRowTailV1

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

def capQ : ℝ := 145439301924411204 / 10 ^ 30
def capIn : ℝ := 100000002914722279 / 10 ^ 30
def capOut : ℝ := 133796186878 / 10 ^ 30
def capTail : ℝ := 2311416 / 10 ^ 30

theorem caps_fit : 63 * capQ + capIn + capOut + capTail ≤ 170866218 / (2 : ℝ) ^ 64 := by
  norm_num [capQ, capIn, capOut, capTail]

private def lowRadius : ℝ := 30 / 2 ^ 49
private def diagRadius : ℝ := 18 / 2 ^ 49
private def lowMax : ℝ := 9659839763251539 / 2 ^ 49
private def diagMax : ℝ := 5671392523127411 / 2 ^ 49

private def residualCap (h : ℝ) : ℝ :=
  diagRadius + 2 * ((entryCHi : ℝ) * lowRadius + (entryCRad : ℝ) * lowMax) *
    (2 * h) + 720 / 2 ^ 128

private def lowLoss (h : ℝ) : ℝ :=
  residualCap h +
    (diagMax + diagRadius + 2 * (entryCHi : ℝ) * lowMax * (2 * h) + residualCap h) *
      (2 * (1 / 10 ^ 19) + (1 / 10 ^ 19) ^ 2)

private theorem harmonicUpper : (harmonic 360 : ℝ) ≤ 119252812921722682023 / 2 ^ 64 := by
  have h : hupN 360 = 119252812921722682023 := by decide +kernel
  have hp := harmonic_le_hup 360
  rw [h] at hp
  exact hp

theorem lowLoss_fits : lowLoss (harmonic 360 : ℝ) ≤ capQ := by
  have hC : 0 ≤ entryC := by unfold entryC; positivity
  have hChi := hC.trans entryCoefficient_bounds.1
  have hRad := (abs_nonneg _).trans entryCoefficient_bounds.2
  calc
    _ ≤ lowLoss (119252812921722682023 / 2 ^ 64) := by
      unfold lowLoss residualCap lowRadius lowMax
      gcongr
      all_goals exact harmonicUpper
    _ ≤ _ := by
      norm_num [lowLoss, residualCap, lowRadius, diagRadius, lowMax, diagMax,
        capQ, entryCmid, entryCq, entryCLo, entryCHi, entryCRad,
        AEGIS.CvSTauL12V1.piLo, AEGIS.CvSTauL12V1.piHi]

/-- The true low form has the allowance used in the concrete archive ledger. -/
theorem lowForm_with_cap (t d : ℤ → ℤ) (c : Fin 719 → ℂ)
    (ht : ∀ m ∈ freq, |tau 5 (13 / 8) m - (t m : ℝ) / 2 ^ 49| ≤ 30 / 2 ^ 49)
    (htmax : ∀ m ∈ freq, |(t m : ℝ) / 2 ^ 49| ≤ 9659839763251539 / 2 ^ 49)
    (hd : ∀ n ∈ freq, |cvsEntry 5 (13 / 8) n n - (d n : ℝ) / 2 ^ 49| ≤ 18 / 2 ^ 49)
    (hD : ∀ n ∈ freq, |(d n : ℝ) / 2 ^ 49| ≤ 5671392523127411 / 2 ^ 49) :
    (midQuad (entryInt t d) c).re - capQ * energyMid c ≤ lowForm 5 center c := by
  have e := midpoint_lowForm_lower t d c lowRadius lowMax diagRadius diagMax ht htmax hd hD
  change (midQuad (entryInt t d) c).re - lowLoss (harmonic 360 : ℝ) * energyMid c ≤ _ at e
  have he : 0 ≤ energyMid c := sum_nonneg fun _ _ => sq_nonneg _
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_right lowLoss_fits he) _).trans e

open scoped ComplexConjugate in
theorem unscaledP_le_gap (t d : ℤ → ℤ) (c : Fin 719 → ℂ)
    (hp : 0 ≤ ((∑ i, ∑ j, c i * conj (c j) * (archiveP t d i j : ℂ)) / 2 ^ 528).re)
    (h : scaledPForm t d c ≤ brow63 5 center c - rowBudget lam c) :
    ((∑ i, ∑ j, c i * conj (c j) * (archiveP t d i j : ℂ)) / 2 ^ 528).re ≤
      brow63 5 center c - rowBudget lam c := by
  refine (le_mul_of_one_le_left hp ?_).trans h
  norm_num

end
end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.caps_fit
#print axioms AEGIS.Hfin1500Binding.lowForm_with_cap
#print axioms AEGIS.Hfin1500Binding.unscaledP_le_gap

import Hfin1500Binding
import CvSTauL138SampleV1
import CvSDiagL138ZeroSampleV1

open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSRowTailV1

namespace AEGIS.Hfin1500Binding

theorem sample_entries {M : ℕ} (hM : 5 ≤ M) :
    let scale : ℝ := 2 * Real.pi
    let offScale : ℝ := (13 / 8) / Real.pi / 1500
    (scale * (AEGIS.CvSDiagL138ZeroSampleV1.lo : ℝ) ≤ rowEntry M 0 0 ∧
      rowEntry M 0 0 ≤ scale * (AEGIS.CvSDiagL138ZeroSampleV1.hi : ℝ)) ∧
    (offScale * (AEGIS.CvSTauL138SampleV1.lo : ℝ) ≤ rowEntry M 0 1500 ∧
      rowEntry M 0 1500 ≤ offScale * (AEGIS.CvSTauL138SampleV1.hi : ℝ)) := by
  dsimp only
  have hdiag := AEGIS.CvSDiagL138ZeroSampleV1.diag_mem_zero hM
  have htau := AEGIS.CvSTauL138SampleV1.tau_mem_1500 hM
  constructor
  · rw [rowEntry_eq]
    exact ⟨mul_le_mul_of_nonneg_left hdiag.1 (by positivity),
      mul_le_mul_of_nonneg_left hdiag.2 (by positivity)⟩
  · have hrow : rowEntry M 0 1500 = (13 / 8 : ℝ) / Real.pi / 1500 * tau M (13 / 8) 1500 := by
      rw [rowEntry, if_neg (by norm_num : (0 : ℤ) ≠ 1500), AEGIS.CvSTauPrimeL12V1.tau_zero]
      push_cast
      ring
    rw [hrow]
    exact ⟨mul_le_mul_of_nonneg_left htau.1 (by positivity),
      mul_le_mul_of_nonneg_left htau.2 (by positivity)⟩

end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.sample_entries

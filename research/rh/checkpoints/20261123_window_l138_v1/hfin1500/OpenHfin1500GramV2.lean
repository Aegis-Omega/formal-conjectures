import Hfin1500RankOne
import Hfin1500Width
import Hfin1500ArchivePair

open AEGIS.Hfin1500Binding AEGIS.CvSLowBlockMatrixV1

example : Hfin 5 center 19 (7 / 5) lam (brow63 5 center) := by
  refine (hfin_brow63_iff lam).mpr ?_
  intro c
  done



example :
    (((62751943323787 : ℚ) / 2 ^ 48 : ℚ) : ℝ) ≤ cvsEntry 5 (13 / 8) 1 1 ∧
    cvsEntry 5 (13 / 8) 1 1 ≤ (((62751943323805 : ℚ) / 2 ^ 48 : ℚ) : ℝ) := by
  first | exact AEGIS.CvSDiagL138ZeroSampleV1.diag_mem_zero (by decide) | skip
  done

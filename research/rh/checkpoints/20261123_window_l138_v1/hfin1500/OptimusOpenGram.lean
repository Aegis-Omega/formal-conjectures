import CvSDiagL138OneV1
import Hfin1500RankOne

open AEGIS.Hfin1500Binding

example : Hfin 5 center 19 (7 / 5) lam (brow63 5 center) := by
  have diag := AEGIS.CvSDiagL138V1.diag_mem_one (M := 5) (by norm_num)
  refine (hfin_brow63_iff lam).mpr ?_
  intro c
  done

import Hfin1500LowFormBound
import Hfin1500TauEndpoints
import Hfin1500RankOne

open AEGIS.Hfin1500Binding

set_option pp.numericTypes true in
#check midpoint_lowForm_lower

example : Hfin 5 center 19 (7 / 5) lam (brow63 5 center) := by
  refine (hfin_brow63_iff lam).mpr ?_
  intro c
  done

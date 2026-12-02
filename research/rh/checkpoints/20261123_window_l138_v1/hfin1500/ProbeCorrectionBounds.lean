import Hfin1500CorrectionCap

open AEGIS.Hfin1500Binding AEGIS.CvSRowTailV1 AEGIS.CvSLowBlockMatrixV1

example (t d : ℤ → ℤ) (c : Fin 719 → ℂ)
    (ht : ∀ m ∈ freq, |tau 5 (13 / 8) m - (t m : ℝ) / 2 ^ 49| ≤ 30 / 2 ^ 49)
    (htmax : ∀ m ∈ freq, |(t m : ℝ) / 2 ^ 49| ≤ 9659839763251539 / 2 ^ 49)
    (hd : ∀ n ∈ freq, |cvsEntry 5 (13 / 8) n n - (d n : ℝ) / 2 ^ 49| ≤ 18 / 2 ^ 49)
    (hD : ∀ n ∈ freq, |(d n : ℝ) / 2 ^ 49| ≤ 5671392523127411 / 2 ^ 49) :
    correctionError (entryInt t d) c ≤ capIn * energyMid c := by
  exact correctionError_le_capIn t d c ht htmax hd hD

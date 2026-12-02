import Hfin1500GapAllowances

open AEGIS.Hfin1500Binding

example (t d : ℤ → ℤ) (c : Fin 719 → ℂ) :
    correctionError (entryInt t d) c ≤ capIn * energyMid c := by
  exact correction_energy (yRow c)

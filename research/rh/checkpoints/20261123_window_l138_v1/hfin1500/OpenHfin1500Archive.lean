import Hfin1500ArchiveBinding

open AEGIS.Hfin1500Binding

example (lam : (Fin 719 → ℂ) → Fin 719 → ℂ) :
    Hfin 5 center 19 (7 / 5) lam (brow63 5 center) := by
  rw [hfin_brow63_iff]
  intro c
  done

import Hfin1500SampleBindings

open AEGIS.Hfin1500Binding

example {p : ℕ} (ι : Fin p → ℤ) (ε : ℝ)
    (lam : (Fin p → ℂ) → Fin p → ℂ) :
    Hfin 5 ι 19 ε lam (brow63 5 ι) := by
  rw [hfin_iff_indexed]
  intro c
  first | exact sample_entries (M := 5) (by decide) | skip
  have hEntries := sample_entries (M := 5) (by decide)
  done

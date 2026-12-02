import Hfin1500Pform

open AEGIS.Hfin1500Binding

example (c : Fin 719 → ℂ) : rowBudget lam c ≤ brow63 5 center c := by
  exact rowBudget_eq_corrections c

example (c : Fin 719 → ℂ) : rowBudget lam c ≤ brow63 5 center c := by
  rw [rowBudget_eq_corrections]
  done

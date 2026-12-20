import AegisComparisonV1
import AegisScalePriceV1

/-! Quantitative consequences of the finite comparison. No terminal
Riemann-hypothesis module is imported. Each application is to the same D. -/

namespace AegisOmega.Discrete.Lift
open New Filter Real
noncomputable section
set_option autoImplicit false

theorem fixed_scale_receipts (P : Parameters) {η ε : ℝ}
    (hη : 0 < η) (hle : η ≤ ε) (hlt : ε < 1/100) :
    ∀ᶠ x : ℕ in atTop, PricedData P ε η x :=
  price_at_fixed_scale P hη hle hlt fourth_power_cost

theorem subpower_integer (P : Parameters) : arithmeticRate P :=
  variable_integer P (fun D _ _ => fourth_power_cost D)

theorem subpower_real (P : Parameters) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      fixedCost P * premium P (x+1) * √x + density P.q₀ * (1/(4*x)) :=
  quote_real P (subpower_integer P)

theorem cap_at_every_level : allCaps :=
  fun P => cap_of_rate P (subpower_integer P)

theorem simultaneous_nonvanishing (m : ℕ) [NeZero m] {β H : ℝ}
    (hb : 1/2 < β) (hH : 0 ≤ H) :
    ∀ s : ℂ, β < s.re → |s.im| ≤ H → s ≠ 1 →
      ∀ χ : DirichletCharacter ℂ m, χ.LFunction s ≠ 0 :=
  all_character_box cap_at_every_level m hb hH

#print axioms fixed_scale_receipts
#print axioms subpower_integer
#print axioms subpower_real
#print axioms cap_at_every_level
#print axioms simultaneous_nonvanishing
end
end AegisOmega.Discrete.Lift

namespace AegisOmega
open Discrete.Lift

/-- Includes imprimitive characters. Exclude the boundary where imprimitive
Euler factors may vanish. -/
theorem dirichlet_strip {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) (hz : χ.LFunction s = 0) :
    s.re = 1/2 :=
  strip_of_caps cap_at_every_level χ hs ht hz

#print dirichlet_strip
#print axioms dirichlet_strip
end AegisOmega

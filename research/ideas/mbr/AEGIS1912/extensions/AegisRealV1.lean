import AegisChordV1

/-! From the fourth-power arithmetic nodes to the entire positive real tail.
Everything is one sided throughout. -/
namespace AegisOmega.Discrete.Lift
open New Filter Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

private lemma gap {x r : ℝ} (hr : 7 ≤ r) (ha : r^4 + 1 ≤ x) :
    (((r+1)^4+1) - (r^4+1))^2 / (4*x) ≤ 25/4 * √x := by
  have hr' : 0 ≤ r := by linarith
  have hx : 0 < x := by linarith [pow_nonneg hr' 4]
  have ht := sub_nonneg.mpr hr
  have hlt : (r+1)^4+1 - (r^4+1) ≤ 5*r^3 := by
    linarith only [ht, pow_nonneg ht 2, pow_nonneg ht 3]
  have h₁ : r^4 ≤ x := by linarith
  have h₂ : r^2 ≤ √x := by
    rw [Real.le_sqrt (sq_nonneg _) hx.le, ← pow_mul]
    exact h₁
  rw [div_le_iff₀ (by positivity : 0 < 4*x)]
  calc
    _ ≤ (5*r^3)^2 := by
      apply pow_le_pow_left₀ _ hlt
      exact sub_nonneg.mpr (add_le_add_left (by gcongr; linarith) _)
    _ = 25/4 * r^2 * (4*r^4) := by ring
    _ ≤ _ := by gcongr

/-- Even at exponent 1/2 the gap adds at most 25/(4 φ(q)) to the
constant. At exponents above 1/2 the gap is lower order. -/
theorem continuous_of_fourth (d q : ℕ) [Fact d.Prime] [NeZero q] {C β : ℝ}
    (hc : 0 ≤ C) (hp : 0 ≤ β) (ht : β ≤ 1)
    (h : ∀ᶠ r : ℕ in atTop, ((r:ℝ)^4+1) * primeRemainder d q ((r:ℝ)^4+1) ≤
      C * ((r:ℝ)^4+1)^β) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder d q x ≤ C * x^β + density q * (25/4 * √x) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (7:ℕ)))
  filter_upwards [eventually_ge_atTop ((R:ℝ)^4 + 1)] with x hx
  have h₀ : 0 ≤ x-1 := by linarith [show 0 ≤ (R:ℝ)^4 by positivity]
  have hr₀ : R^4 ≤ ⌊x-1⌋₊ := (Nat.le_floor_iff h₀).mpr (by push_cast; linarith)
  let r := Nat.nthRoot 4 ⌊x-1⌋₊
  have hr : R ≤ r := (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr hr₀
  obtain ⟨h₁,h₇⟩ := hR r hr
  have h₂ := (hR (r+1) (by omega)).1
  push_cast at h₂
  have h₇' : 7 ≤ (r:ℝ) := by exact_mod_cast h₇
  have hl : (r:ℝ)^4 + 1 ≤ x := by
    have hk : r^4 ≤ ⌊x-1⌋₊ := Nat.pow_nthRoot_le (.inl (by decide))
    have he := (Nat.le_floor_iff h₀).mp hk
    push_cast at he
    linarith
  have hu : x ≤ ((r:ℝ)+1)^4+1 := by
    have hk : ⌊x-1⌋₊ < (r+1)^4 := Nat.lt_pow_nthRoot_add_one (by decide) _
    have he := Nat.lt_of_floor_lt hk
    push_cast at he
    linarith
  have hab : (r:ℝ)^4+1 < ((r:ℝ)+1)^4+1 := by gcongr; linarith
  exact (signed_between d q (by positivity) hab hl hu hc hp ht h₁ h₂).trans
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (gap h₇' hl) (density_pos q).le))

/-- Adjacent natural samples lead to the sharper error 1/(4 x φ(q)). -/
theorem continuous_of_integer (d q : ℕ) [Fact d.Prime] [NeZero q] {C β : ℝ}
    (hc : 0 ≤ C) (hp : 0 ≤ β) (ht : β ≤ 1)
    (h : ∀ᶠ n : ℕ in atTop, (n:ℝ) * primeRemainder d q n ≤ C * (n:ℝ)^β) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder d q x ≤ C * x^β + density q * (1/(4*x)) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (1:ℕ)))
  filter_upwards [eventually_ge_atTop (R:ℝ)] with x hx
  have hr := Nat.le_floor hx
  obtain ⟨h₁,hpos⟩ := hR _ hr
  have h₂ := (hR (⌊x⌋₊+1) (by omega)).1
  have hp' : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast hpos
  push_cast at h₂
  simpa only [add_sub_cancel_left, one_pow] using
    signed_between d q hp' (lt_add_one _) (Nat.floor_le (le_trans (by positivity) hx))
      (Nat.lt_floor_add_one x).le hc hp ht h₁ h₂

#print axioms continuous_of_fourth
#print axioms continuous_of_integer
end
end AegisOmega.Discrete.Lift

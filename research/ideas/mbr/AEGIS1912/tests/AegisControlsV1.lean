import AegisPriceV1

/-!
# Negative controls on the actual twisted signal
Kept outside the proof's import graph. No zero-location theorem is used.
-/
namespace AegisOmega.Discrete.Lift.Controls
open Finset Filter Real New Topology
noncomputable section

theorem linear_fails {G : ℕ → ℝ} {β δ : ℝ} (hb : β < 1) (hd : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop, δ * n ≤ G n) : ¬ Corners G β := by
  rintro ⟨C,_,hc⟩
  have hs : Tendsto (fun n : ℕ => C * (n:ℝ) ^ (β-1)) atTop (𝓝 0) := by
    have hz := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using (tendsto_const_nhds (x:=C)).mul hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (hs.eventually (gt_mem_nhds hd)))
  obtain ⟨r,hr,hr',t,ht,_,hct⟩ := ((eventually_ge_atTop N).and
    ((eventually_gt_atTop 0).and hc)).exists
  have he : r ≤ r^4 := Nat.le_self_pow (by decide) _
  have hp : 0 < (t:ℝ) := by exact_mod_cast hr'.trans_le (he.trans ht)
  obtain ⟨hx,hy⟩ := hN t (hr.trans (he.trans ht))
  rw [rpow_sub hp,rpow_one,← mul_div_assoc,div_lt_iff₀ hp] at hy
  exact (hx.trans hct).not_gt hy

variable {d q : ℕ} [Fact d.Prime] [NeZero q]

lemma sublinear (hd : d ≠ 2) (hc : q.Coprime d) {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, |volume d q n| ≤ δ * n := by
  have hx : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht := (tendsto_primeRemainder hd hc).comp hx
  filter_upwards [ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ/4 by
     rw [abs_zero]; positivity)), eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((2 * (|centre d q|+density q))/δ))] with n h hn hz
  change |primeRemainder d q ((n:ℝ)+1)| < δ/4 at h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hp] at hz
  have h₁ := mul_lt_mul_of_pos_left (abs_lt.mp h).1 (show 0 < (n:ℝ)+1 by positivity)
  have h₂ := mul_lt_mul_of_pos_left (abs_lt.mp h).2 (show 0 < (n:ℝ)+1 by positivity)
  obtain ⟨h₃,h₄⟩ := node_interval d q n
  have h₅ : 0 < density q := density_pos _
  have h₆ := mul_le_mul_of_nonneg_left hn' hp.le
  exact abs_le.mpr ⟨by linarith [neg_le_abs (centre d q)],by linarith [le_abs_self (centre d q)]⟩

theorem rank_one (d q : ℕ) [Fact d.Prime] [NeZero q] (δ : ℝ) (n : ℕ) :
    area (flow d q) (offset d q + δ) n = volume d q n - δ*n := by
  rw [volume,area_formula,area_formula]
  ring

/-- A constant upward error in the area slope cannot be tolerated
even on a mesh with one node selected per fourth-power interval.
The other orientation passes automatically, even with C = 0. -/
theorem opposite_sides (hd : d ≠ 2) (hc : q.Coprime d) {δ β : ℝ}
    (hp : 0 < δ) (hb : β < 1) :
    ¬ Corners (area (flow d q) (offset d q + -δ)) β ∧
      Corners (area (flow d q) (offset d q + δ)) β := by
  have he := sublinear hd hc (half_pos hp)
  constructor
  · refine linear_fails hb (half_pos hp) ?_
    filter_upwards [he] with n hn
    rw [rank_one]
    linarith [(abs_le.mp hn).1]
  · refine ⟨0, le_rfl, ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    filter_upwards [eventually_ge_atTop N] with r hr
    refine ⟨r^4, le_rfl, Nat.pow_le_pow_left (by omega) _, ?_⟩
    rw [zero_mul,rank_one]
    have h := hN (r^4) (hr.trans (Nat.le_self_pow (by decide) r))
    linarith [(abs_le.mp h).2, mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) (r^4))]

#print axioms opposite_sides
end
end AegisOmega.Discrete.Lift.Controls

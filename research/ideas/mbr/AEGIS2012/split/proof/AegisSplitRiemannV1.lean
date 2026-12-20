import AegisSplitBoundV1

/-!
# From the absolute logarithmic-loss profile to the fourth-power mesh

Only the upper bound is needed. The nodal identity evaluates the
arithmetic remainder at t+1, where the mesh variable is t = r^4.
The previous AEGIS terminal theorems are not imported.
-/
namespace AegisOmega
namespace Discrete.Lift
open New Real Filter

theorem split_samples : SampleInput := by
  intro d inst hd β hb _
  let P : Parameters := ⟨18480, d, dvd_rfl, inst.out, by omega⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp (split_power P hb)
  let a := |centre d 18480| + density 18480
  have ha : 0 ≤ a := add_nonneg (abs_nonneg _) (density_pos _).le
  have hβ : 0 ≤ β := by linarith
  refine ⟨2^β + a, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop X] with r hr hx
  let t := r^4
  have ht : r ≤ t := Nat.le_self_pow (by decide : 4 ≠ 0) _
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast hr.trans ht
  have hr' : (r:ℝ) ≤ t := by exact_mod_cast ht
  have hnode := (node_interval d 18480 t).2
  have hz : ((t:ℝ)+1) * primeRemainder d 18480 ((t:ℝ)+1) ≤ (↑t+1)^β :=
    hX _ ((hx.trans hr').trans (le_add_of_nonneg_right zero_le_one))
  have hu : ((t:ℝ)+1)^β ≤ (2:ℝ)^β * (t:ℝ)^β := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith) hβ
  have ha' := le_mul_of_one_le_right ha (one_le_rpow ht1 hβ)
  refine ⟨t, le_rfl, Nat.pow_le_pow_left (Nat.le_succ _) 4, ?_⟩
  unfold a at *
  linarith only [hnode, hz, hu, ha', le_abs_self (centre d 18480)]

end Discrete.Lift

/-- The arithmetic input uses two dimensions and one set of weights. -/
theorem split_riemannHypothesis : _root_.RiemannHypothesis := by
  exact Discrete.Lift.rh_of_samples Discrete.Lift.split_samples

#check @split_riemannHypothesis
#print _root_.RiemannHypothesis
#print split_riemannHypothesis
#print axioms Discrete.Lift.split_samples
#print axioms split_riemannHypothesis
end AegisOmega

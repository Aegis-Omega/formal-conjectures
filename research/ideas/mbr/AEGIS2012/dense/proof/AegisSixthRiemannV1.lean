import AegisSixthSamplesV1

/-!
# From the seven-sixths index comparison to the standard statement

Only the nodes t = r⁴ are used in the analytic implication. The prime
estimate is taken at t+1, as required by the exact endpoint identity.
-/

namespace AegisOmega
namespace Discrete.Lift
open New Real Filter

theorem sixth_samples : SampleInput := by
  intro d inst hd β hβ _
  let ε : ℝ := min ((β - 1/2)/(5/4)) (1/200)
  have he : 0 < ε := lt_min (by linarith) (by norm_num)
  have he' : ε < 1/100 := (min_le_right _ _).trans_lt (by norm_num)
  have hb : 1/2 + (7/6)*ε + ε/12 ≤ β := by
    have h₁ : ε ≤ (β-1/2)/(5/4) := min_le_left ..
    linarith
  have hb' : 0 ≤ β := by linarith
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (prime_bound_dense hd he he'
    (show 0 < ε/12 by linarith) (by linarith) hb)
  let K := 1100*((18480:ℕ).totient:ℝ)+2
  let C := |centre d 18480| + density 18480
  have hp : 0 ≤ K := by unfold K; positivity
  have hc : 0 ≤ C := add_nonneg (abs_nonneg _) (density_pos _).le
  refine ⟨K*2^β+C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max Z 1)] with r hr
  let t := r^4
  have ht : r ≤ t := Nat.le_self_pow (by decide : 4 ≠ 0) r
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ((le_max_right Z 1).trans hr).trans ht
  have hzt : Z ≤ t+1 := ((le_max_left Z 1).trans hr).trans (ht.trans (Nat.le_succ _))
  have h3 : ((t:ℝ)+1)*primeRemainder d 18480 ((t:ℝ)+1) ≤ K*(↑t+1)^β := by
    simpa only [Nat.cast_add,Nat.cast_one,K] using hZ _ hzt
  have h4 : ((t:ℝ)+1)^β ≤ (2:ℝ)^β*(t:ℝ)^β := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith) hb'
  have h5 := mul_le_mul_of_nonneg_left (one_le_rpow ht1 hb') hc
  refine ⟨t,le_rfl,Nat.pow_le_pow_left (Nat.le_succ _) 4,?_⟩
  have hnode := (node_interval d 18480 t).2
  unfold C at *
  linarith only [hnode,h3,h5,le_abs_self (centre d 18480),mul_le_mul_of_nonneg_left h4 hp]

end Discrete.Lift
open Discrete.Lift

theorem seven_sixths_riemannHypothesis : _root_.RiemannHypothesis := by
  exact rh_of_samples sixth_samples

#check seven_sixths_riemannHypothesis
#print _root_.RiemannHypothesis
#print seven_sixths_riemannHypothesis
#print axioms seven_sixths_riemannHypothesis

end AegisOmega

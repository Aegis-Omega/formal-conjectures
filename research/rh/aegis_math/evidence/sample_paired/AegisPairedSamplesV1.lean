/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in the accompanying package.
AEGIS Ω, adapted from the #92 arithmetic and mesh. See ATTRIBUTION.md.
-/

module

public import AegisPairedCostV1
public import FormalConjecturesUtil.AegisQ20.AegisMeshV1

@[expose] public section

/-!
# One shared endpoint per pair of fourth-power windows

The arithmetic abscissa is the endpoint plus one, as dictated by
`node_interval`. Only the arithmetic values on this sequence are consumed.
-/

set_option maxHeartbeats 2400000

namespace AegisOmega.Paired
open New Real Filter AegisOmega.Discrete.Lift

def edge (j : ℕ) := (2*j)^4
def sample (j : ℕ) := edge j + 1

theorem covers (r : ℕ) :
    r^4 ≤ edge ((r+1)/2) ∧ edge ((r+1)/2) ≤ (r+1)^4 := by
  unfold edge
  exact ⟨Nat.pow_le_pow_left (by omega) 4, Nat.pow_le_pow_left (by omega) 4⟩

theorem cofinal : Tendsto sample atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop k] with j hj
  have h : 2*j ≤ edge j := Nat.le_self_pow (by decide : 4 ≠ 0) _
  unfold sample
  omega

/-- The reduction accepts samples at the even roots only. -/
theorem shared {d q : ℕ} [Fact d.Prime] [NeZero q] {β C : ℝ} (hb : 0 ≤ β)
    (hc : 0 ≤ C)
    (h : ∀ᶠ j : ℕ in atTop, (sample j:ℝ) * primeRemainder d q (sample j) ≤
      C * (sample j:ℝ)^β) :
    Corners (volume d q) β := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let a := |centre d q| + density q
  have ha : 0 ≤ a := add_nonneg (abs_nonneg _) (density_pos _).le
  refine ⟨C * 2^β + a, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*N + 1)] with r hr
  let j := (r+1)/2
  let t := edge j
  have hx : N ≤ j := by unfold j; omega
  obtain ⟨hl,hu⟩ := covers r
  have ht : 1 ≤ t := (one_le_pow₀ (by omega : 1 ≤ r)).trans hl
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu' : ((t:ℝ)+1)^β ≤ (2:ℝ)^β * (t:ℝ)^β := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith only [h1]) hb
  have hz := hN j hx
  change ((↑(t+1:ℕ)):ℝ) * primeRemainder d q (↑(t+1:ℕ)) ≤ C * (↑(t+1:ℕ):ℝ)^β at hz
  push_cast at hz
  have ha' := le_mul_of_one_le_right ha (one_le_rpow h1 hb)
  have node := (node_interval d q t).2
  refine ⟨t, hl, hu, ?_⟩
  unfold a at *
  linarith only [node, hz, mul_le_mul_of_nonneg_left hu' hc, ha', le_abs_self (centre d q)]

theorem arithmetic_samples : SampleInput := by
  intro d inst hd β hb _
  let P : Parameters := ⟨18480, d, dvd_rfl, inst.out, by omega⟩
  exact shared (by linarith only [hb]) (by positivity) (along P cofinal hb)

/-- A direct consumer of the original #92 mesh, with no real interpolation
or terminal theorem supplied as an argument. -/
theorem paired_riemannHypothesis : _root_.RiemannHypothesis := by
  exact rh_of_samples arithmetic_samples

#print axioms shared
#print axioms arithmetic_samples
#print axioms paired_riemannHypothesis
#print paired_riemannHypothesis

end AegisOmega.Paired

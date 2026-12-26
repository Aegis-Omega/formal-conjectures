/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

public import FormalConjecturesUtil.AegisQ20.New.Reduction.Zeros.PrimeNumberTheorem
public import FormalConjecturesUtil.AegisQ20.New.Reduction.PrimeSums

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# The signed nonsplit weight on the full cutoff

New.primeRemainder and the unconditional fixed-modulus convergence theorem
are from Levent Alpöge, Anthropic readable edition, lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207. The two scales below recover
the whole sharp sum from below the old secondary cutoff. No estimate for
a zero to the right of the critical line is used here.
-/
noncomputable section
namespace AegisOmega.SplitFee
open New Real Finset Filter
open scoped Topology

/-- This kernel is exact up to and including the lower boundary. -/
def ramp (y : ℝ) (n : ℕ) : ℝ :=
  2 * (1 / (n:ℝ) - 1 / (2*y))⁺ - (1 / (n:ℝ) - 1 / y)⁺

theorem ramp_eq {y : ℝ} {n : ℕ} (hn : 0 < n) (hny : (n : ℝ) ≤ y) :
    ramp y n = 1 / (n:ℝ) := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have hy := h.trans_le hny
  have h₁ := one_div_le_one_div_of_le h hny
  have h₂ := one_div_le_one_div_of_le h (show (n:ℝ) ≤ 2 * y by linarith)
  rw [ramp, posPart_of_nonneg (sub_nonneg.mpr h₂), posPart_of_nonneg (sub_nonneg.mpr h₁)]
  field_simp
  ring

theorem ramp_nonneg {y : ℝ} (hy : 0 < y) (n : ℕ) : 0 ≤ ramp y n := by
  have h := one_div_le_one_div_of_le hy (show y ≤ 2 * y by linarith)
  have ht : (1 / (n:ℝ) - 1 / y)⁺ ≤ (1 / (n:ℝ) - 1 / (2*y))⁺ := by
    simp only [posPart_def]
    exact max_le_max (sub_le_sub_left h _) le_rfl
  unfold ramp
  linarith only [ht,posPart_nonneg (1 / (n:ℝ) - 1 / (2*y))]

variable (d : ℕ) [Fact d.Prime]

/-- Both signs on R are used before estimating the result. -/
theorem exact_doubling {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ Icc 1 ⌊2*y⌋₊, lambdaKResidueClass d 1 n * ramp y n =
      log y + 2 * log 2 + (logDerivMean d 1 1).re +
        2 * primeRemainder d 1 (2*y) - primeRemainder d 1 y := by
  rw [primeRemainder_eq_sum_posPart (mul_pos (by norm_num : (0:ℝ)<2) hy)
        (A := ⌊2*y⌋₊) le_rfl,
      primeRemainder_eq_sum_posPart hy (Nat.floor_mono (show y ≤ 2*y by linarith)),
      Nat.totient_one,Nat.cast_one,log_mul (by norm_num : (2:ℝ) ≠ 0) hy.ne']
  simp only [ramp,mul_sub,mul_left_comm (lambdaKResidueClass _ _ _) (2:ℝ),
    sum_sub_distrib,← mul_sum]
  ring

lemma nonsplit_point {y : ℝ} {p : ℕ} (hp : p.Prime) (hpy : (p:ℝ) < y)
    (hn : chiK d p ≠ 1) :
    2 * (log p / p) = lambdaKResidueClass d 1 p * ramp y p +
      if p = d then log d / d else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [ramp_eq hp.pos hpy.le,lambdaKResidueClass]
  have hv : ArithmeticFunction.vonMangoldt.residueClass (1:ZMod 1) p = log p := by
    simp [ArithmeticFunction.vonMangoldt.residueClass,Set.indicator,
      Subsingleton.elim (p:ZMod 1) 1,ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [hv]
  rcases chiK_cases d p with ⟨he,h⟩|⟨he,h|h⟩
  · rw [ite_eq_left he, h, ← he]
    norm_num
    ring
  · exact (hn h).elim
  · rw [ite_eq_right he,h]
    norm_num
    ring

/-- No replacement by all primes. The only ramified prime is counted once. -/
theorem nonsplit_cut {y : ℝ} (hy : 0 < y) (U : Finset ℕ)
    (hu : ∀ p ∈ U, (p:ℝ) < y ∧ p.Prime ∧ chiK d p ≠ 1) :
    2 * (∑ p ∈ U, log p / p) ≤
      log y + 2 * log 2 + (logDerivMean d 1 1).re +
        2 * primeRemainder d 1 (2*y) - primeRemainder d 1 y + log d / d := by
  have hsub : U ⊆ Icc 1 ⌊2*y⌋₊ := by
    intro p hp
    obtain ⟨ht,hq,_⟩ := hu p hp
    exact mem_Icc.mpr ⟨hq.pos,Nat.le_floor (by linarith)⟩
  rw [← exact_doubling d hy,mul_sum]
  calc
    _ = ∑ p ∈ U, (lambdaKResidueClass d 1 p * ramp y p +
        if p = d then log d / d else 0) := sum_congr rfl fun p hp =>
      nonsplit_point d (hu p hp).2.1 (hu p hp).1 (hu p hp).2.2
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq']
      refine add_le_add (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
        mul_nonneg (lambdaKResidueClass_nonneg d 1 n) (ramp_nonneg hy n)) ?_
      split
      · exact le_rfl
      · have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (Fact.out : d.Prime).one_le
        exact div_nonneg (log_nonneg hd) (by positivity)

/-- Uniform in the finite set, at fixed field. The extra unit pays the level N. -/
theorem arithmetic_cap (hd : d ≠ 2) {κ : ℝ} (hk : 15/2 < κ) :
    ∀ᶠ y : ℝ in atTop, ∀ U : Finset ℕ,
      (∀ p ∈ U, (p:ℝ) < y ∧ p.Prime ∧ chiK d p ≠ 1) →
      15 * (∑ p ∈ U, log p / p) + 1 ≤ κ * log y := by
  have ht := tendsto_primeRemainder hd (Nat.coprime_one_left d)
  have hR : ∀ᶠ z : ℝ in atTop, |primeRemainder d 1 z| ≤ 1 :=
    ht.eventually (by
      have h : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 :=
        (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by norm_num))
      exact h.mono fun _ he => he.le)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hR
  let K : ℝ := 15/2 * (2*log 2 + (logDerivMean d 1 1).re + log d / d + 3) + 1
  have hgap : 0 < κ - 15/2 := by linarith
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (K / (κ-15/2))] with y h hy hK
  intro U hu
  have he := nonsplit_cut d hy U hu
  have ho := (abs_le.mp (hM y h)).1
  have hw := (abs_le.mp (hM (2*y) (by linarith))).2
  have hb := (div_le_iff₀ hgap).mp hK
  unfold K at hb
  linarith only [he,ho,hw,hb]

#print axioms ramp_eq
#print axioms exact_doubling
#print axioms nonsplit_point
#print axioms nonsplit_cut
#print axioms arithmetic_cap
end AegisOmega.SplitFee

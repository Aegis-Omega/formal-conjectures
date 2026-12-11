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

import VortexGRHDirichletV1
import VortexRHV1

/-!
# The vortex hypothesis implies RH and GRH mod 9 (conditional)

**V(θ)**: for each of the six vortex classes `a ∈ {1,2,4,8,7,5} = (ZMod 9)ˣ`,
`ψ(n; a) − n/6 = O(n^θ)`.

`vortex_hypothesis_zero_free`: if `0 < θ` and V(θ) holds, then `ζ` and every non-principal
Dirichlet L-function mod 9 have no zero with `Re s > θ`.
With `θ = 1/2 + ε` for all ε > 0 this is RH plus GRH for the five non-principal characters mod 9.

The missing class (multiples of 3) only contains powers of 3: `T(n) = ∑_{k ≤ n, 3 ∣ k} Λ(k) ≤ log n`
(`T_le_log`), so `ψ(n) − n = ∑_a (ψ(n; a) − n/6) + T(n)` (`psi_decomp`).

Conditional: V(1/2 + ε) is equivalent to RH + GRH mod 9; nothing here proves it.
-/

namespace VortexIdeas

open Filter Finset ArithmeticFunction Asymptotics
open scoped LSeries.notation

/-- Prime-power mass in the non-vortex class (multiples of 3). -/
noncomputable def T3 (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, if 3 ∣ k then Λ k else 0

lemma T3_nonneg (n : ℕ) : 0 ≤ T3 n :=
  Finset.sum_nonneg fun k _ => by split_ifs <;> simp [vonMangoldt_nonneg]

lemma T3_le_log (n : ℕ) : T3 n ≤ Real.log n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [T3]
  set m := Nat.log 3 n
  have himg : ((Icc 1 n).filter fun k => 3 ∣ k ∧ Λ k ≠ 0) ⊆ (Icc 1 m).image (3 ^ ·) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkn⟩, h3, hΛ⟩ := hk
    obtain ⟨p, j, hp, hj, rfl⟩ := isPrimePow_nat_iff _ |>.1 (vonMangoldt_ne_zero_iff.1 hΛ)
    have : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
      (Nat.prime_three.dvd_of_dvd_pow h3)).symm
    subst this
    exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj, Nat.le_log_of_pow_le (by norm_num) hkn⟩, rfl⟩
  have h1 : T3 n = ∑ k ∈ (Icc 1 n).filter (fun k => 3 ∣ k ∧ Λ k ≠ 0), Λ k := by
    rw [T3, ← Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h3 : 3 ∣ k <;> by_cases hΛ : Λ k = 0 <;> simp [h3, hΛ]
  have h2 : ∑ k ∈ (Icc 1 m).image (3 ^ ·), Λ k = m * Real.log 3 := by
    rw [Finset.sum_image fun a _ b _ h => Nat.pow_right_injective (by norm_num : 2 ≤ 3) h]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [vonMangoldt_apply_pow (Nat.pos_iff_ne_zero.1 (Finset.mem_Icc.1 hj).1), vonMangoldt_apply_prime Nat.prime_three]]
    simp
  have h3 : (m : ℝ) * Real.log 3 ≤ Real.log n := by
    have hp : 3 ^ m ≤ n := Nat.pow_log_le_self 3 hn.ne'
    have : ((3 ^ m : ℕ) : ℝ) ≤ n := by exact_mod_cast hp
    calc (m : ℝ) * Real.log 3 = Real.log ((3 ^ m : ℕ) : ℝ) := by push_cast; rw [Real.log_pow]
      _ ≤ Real.log n := Real.log_le_log (by positivity) this
  rw [h1]
  calc _ ≤ ∑ k ∈ (Icc 1 m).image (3 ^ ·), Λ k :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun k _ _ => vonMangoldt_nonneg
    _ = m * Real.log 3 := h2
    _ ≤ _ := h3

lemma isUnit_iff_not_three_dvd (k : ℕ) : IsUnit (k : ZMod 9) ↔ ¬ 3 ∣ k := by
  have key : ∀ r < 9, (IsUnit ((r : ℕ) : ZMod 9) ↔ ¬ 3 ∣ r) := by
    intro r hr
    rw [isUnit_iff_exists_inv]
    revert r; decide
  have h := key (k % 9) (Nat.mod_lt _ (by norm_num))
  rw [ZMod.natCast_mod] at h
  rw [h]
  constructor <;> intro h' h'' <;> apply h' <;> omega

/-- `ψ(n) = ∑_{vortex a} ψ(n; a) + T(n)`. -/
lemma psi_decomp (n : ℕ) :
    ∑ k ∈ Icc 1 n, (Λ k : ℂ) = ∑ a : (ZMod 9)ˣ, psiClass n a + (T3 n : ℂ) := by
  simp only [psiClass, T3]
  push_cast
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : IsUnit (k : ZMod 9)
  · have h3 : ¬ 3 ∣ k := (isUnit_iff_not_three_dvd k).1 hk
    rw [Finset.sum_eq_single hk.unit]
    · simp [h3]
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Units.ext (by simp [← h]))
    · simp
  · have h3 : 3 ∣ k := by by_contra h; exact hk ((isUnit_iff_not_three_dvd k).2 h)
    rw [Finset.sum_eq_zero fun b _ => by
      rw [if_neg]; intro h; rw [h] at hk; exact hk b.isUnit]
    simp [h3]

theorem vortex_hypothesis_psi {θ : ℝ} (hθ : 0 < θ)
    (hV : ∀ a : (ZMod 9)ˣ, (fun n : ℕ ↦ psiClass n a - (n : ℂ) / 6) =O[atTop] fun n ↦ (n : ℝ) ^ θ) :
    (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, (Λ k : ℂ)) - n) =O[atTop] fun n ↦ (n : ℝ) ^ θ := by
  have hcard : (Fintype.card (ZMod 9)ˣ : ℂ) = 6 := by
    rw [ZMod.card_units_eq_totient, show (9 : ℕ) = 3 ^ (1 + 1) from rfl,
      Nat.totient_prime_pow_succ Nat.prime_three]; norm_num
  have hEq : (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, (Λ k : ℂ)) - n) =
      fun n ↦ (∑ a : (ZMod 9)ˣ, (psiClass n a - (n : ℂ) / 6)) + (T3 n : ℂ) := by
    funext n
    rw [psi_decomp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    ring
  rw [hEq]
  refine (IsBigO.fun_sum fun a _ => hV a).add ?_
  have hlog : (fun n : ℕ ↦ Real.log n) =O[atTop] fun n ↦ (n : ℝ) ^ θ :=
    ((isLittleO_log_rpow_atTop hθ).isBigO).comp_tendsto tendsto_natCast_atTop_atTop
  refine IsBigO.trans ?_ hlog
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (T3_nonneg n), one_mul]
  exact (T3_le_log n).trans (le_abs_self _)

/-- **Vortex hypothesis ⇒ RH + GRH mod 9 (conditional).** -/
theorem vortex_hypothesis_zero_free {θ : ℝ} (hθ : 0 < θ)
    (hV : ∀ a : (ZMod 9)ˣ, (fun n : ℕ ↦ psiClass n a - (n : ℂ) / 6) =O[atTop] fun n ↦ (n : ℝ) ^ θ) :
    (∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) ∧
    ∀ χ : DirichletCharacter ℂ 9, χ ≠ 1 → ∀ s : ℂ, θ < s.re → DirichletCharacter.LFunction χ s ≠ 0 :=
  ⟨zeta_zero_free_of_psi hθ.le (vortex_hypothesis_psi hθ hV),
    fun χ hχ => vortex_GRH hθ.le hV χ hχ⟩

end VortexIdeas

#print axioms VortexIdeas.vortex_hypothesis_zero_free

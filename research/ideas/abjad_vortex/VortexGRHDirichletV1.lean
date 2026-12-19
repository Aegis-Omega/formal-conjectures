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

import VortexGRHV1
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The vortex form of GRH mod 9 (conditional theorem)

Vortex classes are the units of `ZMod 9` (the cycle 1 → 2 → 4 → 8 → 7 → 5). Write
`ψ(n; a) = ∑_{k ≤ n, k ≡ a (9)} Λ(k)` (Λ = von Mangoldt) for the prime-power count in class `a`.

`vortex_GRH`: if for every vortex class `a` the error `ψ(n; a) − n/6` is `O(n^θ)` (`0 ≤ θ`), then
every non-principal Dirichlet L-function mod 9 has no zero with `Re s > θ`.
With `θ = 1/2 + ε` this is GRH for the five non-principal characters mod 9.
(The principal character, i.e. ζ itself, needs the pole at 1 and is not covered here.)

This file is outside the guarded `clean-rh` directory because it names the von Mangoldt function;
the analytic content is the generic `CleanRH.VortexGRHV1.zero_free_of_partial_sums`.
-/

namespace VortexIdeas

open Filter Finset ArithmeticFunction Asymptotics
open scoped LSeries.notation

/-- Step 1: a non-principal character with partial sums `O(n^θ)` has no zeros right of `θ`. -/
theorem dirichlet_zero_free {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {θ : ℝ} (hθ : 0 ≤ θ)
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (↗χ * ↗Λ) k) =O[atTop] fun n ↦ (n : ℝ) ^ θ) :
    ∀ s : ℂ, θ < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  have hLeq : ∀ s : ℂ, 1 < s.re → DirichletCharacter.LFunction χ s = LSeries ↗χ s :=
    fun s hs => DirichletCharacter.LFunction_eq_LSeries χ hs
  have hne : ∀ s : ℂ, 1 < s.re → DirichletCharacter.LFunction χ s ≠ 0 := fun s hs =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs.le
  refine CleanRH.VortexGRHV1.zero_free_of_partial_sums (↗χ * ↗Λ)
    (DirichletCharacter.differentiable_LFunction hχ) hθ hO
    (fun s hs => DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs) hne ?_
  intro s hs
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds s] LSeries ↗χ :=
    Filter.eventually_of_mem (hopen.mem_nhds hs) (fun z hz => hLeq z hz)
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, ← hLeq s hs, ← hev.deriv_eq]

/-- Prime-power count in residue class `a` up to `n`. -/
noncomputable def psiClass (n : ℕ) (a : ZMod 9) : ℂ :=
  ∑ k ∈ Icc 1 n, if (k : ZMod 9) = a then (Λ k : ℂ) else 0

/-- Step 2 (orthogonality): character sums are combinations of vortex-class errors. -/
theorem char_sum_eq (χ : DirichletCharacter ℂ 9) (hχ : χ ≠ 1) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (↗χ * ↗Λ) k = ∑ a : (ZMod 9)ˣ, χ a * (psiClass n a - (n : ℂ) / 6) := by
  have hsum0 : ∑ a : (ZMod 9)ˣ, χ a = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hχ]
    refine (Finset.sum_map Finset.univ ⟨((↑) : (ZMod 9)ˣ → ZMod 9), Units.val_injective⟩
      (fun x => χ x)).symm.trans ?_
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
    apply χ.map_nonunit
    rintro ⟨u, rfl⟩
    exact hx (Finset.mem_map.2 ⟨u, Finset.mem_univ _, rfl⟩)
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum0, zero_mul, sub_zero,
    psiClass, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.mul_apply, mul_ite, mul_zero]
  by_cases hk : IsUnit (k : ZMod 9)
  · rw [Finset.sum_eq_single hk.unit]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Units.ext (by simp [← h]))
    · simp
  · have : χ (k : ZMod 9) = 0 := χ.map_nonunit hk
    simp only [this, zero_mul]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [if_neg]; intro h; rw [h] at hk; exact hk b.isUnit

/-- **Vortex form of GRH mod 9 (conditional).** -/
theorem vortex_GRH {θ : ℝ} (hθ : 0 ≤ θ)
    (hV : ∀ a : (ZMod 9)ˣ, (fun n : ℕ ↦ psiClass n a - (n : ℂ) / 6) =O[atTop] fun n ↦ (n : ℝ) ^ θ)
    (χ : DirichletCharacter ℂ 9) (hχ : χ ≠ 1) :
    ∀ s : ℂ, θ < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  refine dirichlet_zero_free χ hχ hθ ?_
  have : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (↗χ * ↗Λ) k) =
      fun n ↦ ∑ a : (ZMod 9)ˣ, χ a * (psiClass n a - (n : ℂ) / 6) := funext (char_sum_eq χ hχ)
  rw [this]
  exact IsBigO.fun_sum fun a _ => (hV a).const_mul_left (χ a)

end VortexIdeas

#print axioms VortexIdeas.dirichlet_zero_free
#print axioms VortexIdeas.vortex_GRH

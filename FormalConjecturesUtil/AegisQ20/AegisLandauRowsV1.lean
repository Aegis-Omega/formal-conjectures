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
AEGIS: proofs of the grh-lean lemmas that the Landau end used, from Mathlib and the ZL modules.
The grh-lean import below supplies definitions only (see `alpoge_map/landau_rows`).
-/

module

public import FormalConjecturesUtil.AegisQ20.New.Reduction.Zeros.PrimeError
public import FormalConjecturesUtil.AegisQ20.AegisGqRealV1

@[expose] public section

/-!
# AEGIS Ω: AEGIS proofs for the grh-lean lemmas of the Landau end

The Landau end `AegisOmega.Discrete.Lift.rh_of_samples` (`AegisObstructionV1`, `AegisMeshV1`)
used ten named theorems of grh-lean (Alpöge et al.; `alpoge_map/interface.tsv`). This module
proves nine of them again, as the same statements about the same definitions, without any
grh-lean lemma. The tenth, `New.exists_entireL_quadTwist_ne_zero`, is still used:

* the grh-lean definitions `entireL`, `quadTwist`, `chiK`, `logDerivMean` and
  `lambdaKResidueClass` are, by `rfl`, the ZL definitions `entL`, `quadTwist`, `chiK`, `Gq` and
  `lamK` (`AegisGqAnalyticV1`, `AegisGqSeriesV1`);
* the Dirichlet series identity, the analyticity of `G_q` and the reality of `G_q(1)` are then
  ZL-08a `LSeries_lamK`, ZL-07 `analyticAt_Gq` and ZL-10 `Gq_one_im`;
* the remaining rows are proved here from Mathlib: the bounds `0 ≤ λ(n) ≤ 2 Λ(n)`, Chebyshev's
  bound `∑_{n ≤ N} Λ(n)/n ≤ 2 log N`, the finiteness of the order of `entireL χ`, and the
  logarithmic residue `(z - ρ) f'(z)/f(z) → ord_ρ f` at a zero of any finite order (Mathlib has
  it for simple zeros only, `AnalyticAt.tendsto_mul_logDeriv_simple_zero`).

Each theorem has the name, the binders and the type of the grh-lean lemma it replaces, so a call
site changes only by its namespace. Evidence kind: `lean_kernel` for these nine statements only.
This says nothing about `SampleInput` or `New.exists_entireL_quadTwist_ne_zero`. RH is not proved
here.
-/

namespace AegisOmega.LandauRows

open Complex DirichletCharacter ArithmeticFunction Filter Topology Finset

noncomputable section

/-! ### The grh-lean definitions are the ZL definitions -/

section Definitions

variable {N : ℕ} [NeZero N]

theorem chiK_eq (d : ℕ) [Fact d.Prime] : New.chiK d = GqAnalytic.chiK d := rfl

theorem entireL_eq (χ : DirichletCharacter ℂ N) : New.entireL χ = GqAnalytic.entL χ := rfl

omit [NeZero N] in
theorem quadTwist_eq (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime] :
    New.quadTwist χ d = GqAnalytic.quadTwist χ d := rfl

theorem logDerivMean_eq (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] :
    New.logDerivMean d q = GqAnalytic.Gq d q := rfl

theorem lambdaKResidueClass_eq (d : ℕ) [Fact d.Prime] (q : ℕ) :
    New.lambdaKResidueClass d q = GqAnalytic.lamK d q := rfl

end Definitions

/-! ### The weight `λ(n) = Λ(n) [n ≡ 1 mod q] (1 - (n/d))` -/

section Weights

variable (d : ℕ) [Fact d.Prime] (q : ℕ)

/-- The Legendre symbol takes the values `0`, `1` and `-1`, so `0 ≤ 1 - (n/d) ≤ 2`. -/
theorem one_sub_chiK_bounds (n : ℕ) :
    0 ≤ 1 - (New.chiK d n : ℝ) ∧ 1 - (New.chiK d n : ℝ) ≤ 2 := by
  rcases quadraticChar_isQuadratic (ZMod d) (n : ZMod d) with h | h | h <;>
    simp only [New.chiK, h] <;> norm_num

theorem lambdaKResidueClass_nonneg (n : ℕ) : 0 ≤ New.lambdaKResidueClass d q n :=
  mul_nonneg (vonMangoldt.residueClass_nonneg _ n) (one_sub_chiK_bounds d n).1

variable {d q} in
theorem lambdaKResidueClass_le_two_mul_vonMangoldt (n : ℕ) :
    New.lambdaKResidueClass d q n ≤ 2 * vonMangoldt n := by
  have h := one_sub_chiK_bounds d n
  calc New.lambdaKResidueClass d q n
      = vonMangoldt.residueClass (1 : ZMod q) n * (1 - (New.chiK d n : ℝ)) := rfl
    _ ≤ vonMangoldt n * 2 :=
        mul_le_mul (vonMangoldt.residueClass_le _ n) h.2 h.1 vonMangoldt_nonneg
    _ = 2 * vonMangoldt n := mul_comm _ _

end Weights

/-- Chebyshev's bound `∑_{n ≤ N} Λ(n)/n ≤ 2 log N`. From `Λ * ζ = log`,
`∑_{n ≤ N} Λ(n) ⌊N/n⌋ = ∑_{n ≤ N} log n ≤ N log N`, and `N/n ≤ 2 ⌊N/n⌋` for `1 ≤ n ≤ N`. -/
theorem sum_vonMangoldt_div_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, vonMangoldt n / n ≤ 2 * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Finset.Ioc_self]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hlog : ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N / n : ℕ) : ℝ) = ∑ n ∈ Ioc 0 N, Real.log n := by
    rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
    rfl
  have hterm (n : ℕ) (hn : n ∈ Ioc 0 N) :
      (N : ℝ) * (vonMangoldt n / n) ≤ 2 * (vonMangoldt n * ((N / n : ℕ) : ℝ)) := by
    obtain ⟨h0, hle⟩ := mem_Ioc.1 hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h0
    have h1 : (1 : ℝ) ≤ ((N / n : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hle h0
    have h2 : (N : ℝ) < n * (((N / n : ℕ) : ℝ) + 1) := by
      have := Nat.lt_mul_div_succ N h0
      exact_mod_cast this
    have h3 : (N : ℝ) / n ≤ 2 * ((N / n : ℕ) : ℝ) := by
      rw [div_le_iff₀ hn0]; nlinarith
    calc (N : ℝ) * (vonMangoldt n / n) = vonMangoldt n * ((N : ℝ) / n) := by ring
      _ ≤ vonMangoldt n * (2 * ((N / n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 vonMangoldt_nonneg
      _ = 2 * (vonMangoldt n * ((N / n : ℕ) : ℝ)) := by ring
  have hlogN : ∑ n ∈ Ioc 0 N, Real.log n ≤ N * Real.log N := by
    calc ∑ n ∈ Ioc 0 N, Real.log n ≤ ∑ _n ∈ Ioc 0 N, Real.log N :=
          sum_le_sum fun n hn ↦ Real.log_le_log (Nat.cast_pos.2 (mem_Ioc.1 hn).1)
            (Nat.cast_le.2 (mem_Ioc.1 hn).2)
      _ = N * Real.log N := by simp
  have hmain : (N : ℝ) * ∑ n ∈ Ioc 0 N, vonMangoldt n / n ≤ N * (2 * Real.log N) := by
    calc (N : ℝ) * ∑ n ∈ Ioc 0 N, vonMangoldt n / n
        = ∑ n ∈ Ioc 0 N, (N : ℝ) * (vonMangoldt n / n) := mul_sum _ _ _
      _ ≤ ∑ n ∈ Ioc 0 N, 2 * (vonMangoldt n * ((N / n : ℕ) : ℝ)) := sum_le_sum hterm
      _ = 2 * ∑ n ∈ Ioc 0 N, Real.log n := by rw [← mul_sum, hlog]
      _ ≤ 2 * (N * Real.log N) := by linarith
      _ = N * (2 * Real.log N) := by ring
  exact le_of_mul_le_mul_left hmain hNr

/-! ### Logarithmic residues -/

/-- At a zero of finite order `m` of an analytic function `f`, `(z - ρ) f'(z)/f(z) → m` as
`z → ρ`, `z ≠ ρ`. -/
theorem tendsto_sub_mul_logDeriv {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hfin : analyticOrderAt f ρ ≠ ⊤) :
    Tendsto (fun z ↦ (z - ρ) * logDeriv f z) (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt f ρ : ℂ)) := by
  set m := analyticOrderNatAt f ρ
  obtain ⟨g, hg, hgρ, hfg⟩ := hf.analyticOrderAt_eq_natCast.1 (Nat.cast_analyticOrderNatAt hfin).symm
  have hloc : ∀ᶠ z in 𝓝[≠] ρ, (z - ρ) * logDeriv f z = m + (z - ρ) * logDeriv g z := by
    have h1 : ∀ᶠ z in 𝓝 ρ, f =ᶠ[𝓝 z] fun w ↦ (w - ρ) ^ m * g w := by
      filter_upwards [hfg.eventually_nhds] with z hz
      filter_upwards [hz] with w hw
      simpa [smul_eq_mul] using hw
    have h2 : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hgρ
    have h3 : ∀ᶠ z in 𝓝 ρ, AnalyticAt ℂ g z := hg.eventually_analyticAt
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h3,
      self_mem_nhdsWithin] with z hz1 hz2 hz3 hzρ
    have hs : z - ρ ≠ 0 := sub_ne_zero.2 hzρ
    rw [(logDeriv_congr_nhds hz1).eq_of_nhds,
      logDeriv_mul (f := fun w ↦ (w - ρ) ^ m) (g := g) z (pow_ne_zero _ hs) hz2 (by fun_prop)
        hz3.differentiableAt,
      logDeriv_fun_pow (f := fun w ↦ w - ρ) (by fun_prop) m]
    simp only [logDeriv_apply, deriv_sub_const, deriv_id'']
    field_simp
  have hcont : ContinuousAt (logDeriv g) ρ :=
    hg.deriv.continuousAt.div hg.continuousAt hgρ
  have hlim : Tendsto (fun z ↦ (m : ℂ) + (z - ρ) * logDeriv g z) (𝓝[≠] ρ)
      (𝓝 ((m : ℂ) + (ρ - ρ) * logDeriv g ρ)) :=
    tendsto_const_nhds.add
      ((((continuous_sub_right ρ).tendsto ρ).mul hcont.tendsto).mono_left nhdsWithin_le_nhds)
  rw [sub_self, zero_mul, add_zero] at hlim
  exact hlim.congr' (hloc.mono fun z hz ↦ hz.symm)

/-! ### `entireL χ`: `L(s, χ)`, times `s - 1` for the principal character -/

section EntireL

variable {N : ℕ} (χ : DirichletCharacter ℂ N) [NeZero N]

@[fun_prop]
theorem analyticAt_entireL (s : ℂ) : AnalyticAt ℂ (New.entireL χ) s :=
  (GqAnalytic.entL_diff χ).analyticAt s

theorem entireL_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : New.entireL χ s ≠ 0 :=
  GqAnalytic.entL_ne_zero χ hs

/-- `entireL χ` is entire and `entireL χ 1 ≠ 0`, so its order is finite everywhere. -/
theorem analyticOrderAt_entireL_ne_top (s : ℂ) : analyticOrderAt (New.entireL χ) s ≠ ⊤ := by
  have h1 : analyticOrderAt (New.entireL χ) 1 ≠ ⊤ := by
    rw [(analyticAt_entireL χ 1).analyticOrderAt_eq_zero.2 (entireL_ne_zero χ (by simp))]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (fun z _ ↦ analyticAt_entireL χ z)
    isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ s) h1

theorem analyticOrderNatAt_entireL_eq_zero_iff (s : ℂ) :
    analyticOrderNatAt (New.entireL χ) s = 0 ↔ New.entireL χ s ≠ 0 := by
  rw [← (analyticAt_entireL χ s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_entireL_ne_top χ s), Nat.cast_eq_zero]

theorem tendsto_sub_mul_logDeriv_entireL (s : ℂ) :
    Tendsto (fun z ↦ (z - s) * logDeriv (New.entireL χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (New.entireL χ) s : ℂ)) :=
  tendsto_sub_mul_logDeriv (analyticAt_entireL χ s) (analyticOrderAt_entireL_ne_top χ s)

end EntireL

/-! ### `G_q = logDerivMean d q` -/

section Mean

variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

theorem analyticAt_logDerivMean_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (New.logDerivMean d q) s :=
  GqAnalytic.analyticAt_Gq d q hs

variable {d q} in
theorem LSeries_lambdaKResidueClass_eq_add_logDerivMean (hd : d ≠ 2) (h_cop : q.Coprime d)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ New.lambdaKResidueClass d q n) s =
      s / (Nat.totient q * (s - 1)) + New.logDerivMean d q s :=
  GqAnalytic.LSeries_lamK d hd h_cop hs

variable {d q} in
theorem ofReal_re_logDerivMean_one (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ((New.logDerivMean d q 1).re : ℂ) = New.logDerivMean d q 1 := by
  have h : (GqAnalytic.Gq d q 1).im = 0 := GqAnalytic.Gq_one_im d hd h_cop
  refine Complex.ext (by simp) ?_
  rw [Complex.ofReal_im]
  exact h.symm

variable {d q} in
theorem tendsto_sub_mul_logDerivMean (ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * New.logDerivMean d q z) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (New.entireL (New.quadTwist ψ d)) ρ -
          analyticOrderNatAt (New.entireL ψ) ρ : ℂ)) / Nat.totient q)) := by
  have hψ (ψ : DirichletCharacter ℂ q) : Tendsto
      (fun z ↦ (z - ρ) * logDeriv (New.entireL (New.quadTwist ψ d)) z -
        (z - ρ) * logDeriv (New.entireL ψ) z) (𝓝[≠] ρ)
      (𝓝 ((analyticOrderNatAt (New.entireL (New.quadTwist ψ d)) ρ : ℂ) -
        analyticOrderNatAt (New.entireL ψ) ρ)) :=
    (tendsto_sub_mul_logDeriv_entireL _ ρ).sub (tendsto_sub_mul_logDeriv_entireL ψ ρ)
  have hlin : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝[≠] ρ) (𝓝 0) := by
    have h := ((continuous_sub_right ρ).tendsto ρ).mono_left (nhdsWithin_le_nhds (s := {ρ}ᶜ))
    rwa [sub_self] at h
  have hsum := ((tendsto_finsetSum univ fun ψ _ ↦ hψ ψ).sub hlin).div_const (Nat.totient q : ℂ)
  rw [sub_zero] at hsum
  refine hsum.congr fun z ↦ ?_
  simp only [New.logDerivMean, ← mul_sub, ← mul_sum, mul_div_assoc', mul_sub_one]

end Mean

end

end AegisOmega.LandauRows

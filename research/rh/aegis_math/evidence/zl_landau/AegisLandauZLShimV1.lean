import AegisGqLaplaceV1
import AegisGqRealV1

/-!
# The lemmas of the Landau end, over the ZL definitions

The Landau end of the Q20 tree (`AegisDiscreteV1`, `AegisObstructionV1`, `AegisMeshV1`, ending in
`rh_of_samples`) uses 21 declarations of Alpöge's library directly (kernel graph, HANDOFF §5 Q18).
Ten are definitions or their generated parts: `entireL` (and `entireL.eq_1`), `quadTwist`,
`logDerivMean` (and two auxiliary proofs), `lambdaKResidueClass`, `lambdaKSum`, `primeRemainder`.
The ZL lane (`evidence/zl01`, PR #92) has the same definitions under its own names, with the same
bodies and equal to them by `rfl`: `entL`, `quadTwist`, `Gq`, `lamK`, `lamSum`, `primeRem`
(namespace `AegisOmega.GqAnalytic`).

This file states the other lemmas under their Q20 names, over the ZL definitions, and proves them
from ZL lemmas or from Mathlib alone:

* `analyticAt_entireL`: `entL_diff` (ZL).
* `analyticAt_logDerivMean_of_one_le_re`: `analyticAt_Gq` (ZL).
* `LSeries_lambdaKResidueClass_eq_add_logDerivMean`: `LSeries_lamK` (ZL).
* `ofReal_re_logDerivMean_one`: `Gq_one_im` (ZL).
* `lambdaKResidueClass_le_two_mul_vonMangoldt`: `abs_lamK_le` (ZL).
* `lambdaKResidueClass_nonneg`, `sum_vonMangoldt_div_le`: Mathlib.
* `analyticOrderNatAt_entireL_eq_zero_iff`: `entL_diff`, `entL_ne_zero` (ZL) and Mathlib.
* `tendsto_sub_mul_logDerivMean`: the same, with `tendsto_sub_mul_logDeriv` (Mathlib only).
* the instance `Fact (d : ℕ).Prime` for `d : Nat.Primes`.

The remaining declaration, `exists_entireL_quadTwist_ne_zero` (the choice of the prime `d`), has no
ZL counterpart; `AegisMeshZLV1` takes it as the hypothesis `TwistSelection`.
-/

noncomputable section

open Complex Filter Topology Finset ArithmeticFunction
open scoped Nat

namespace AegisOmega.ZLShim

open AegisOmega.GqAnalytic

/-- A prime given as an element of `Nat.Primes`, as a `Fact`. -/
instance instFactPrimeVal (d : Nat.Primes) : Fact (d : ℕ).Prime := ⟨d.prop⟩

/-- Near a point where `f` is analytic and not locally zero, `(z - s) f'(z) / f(z)` tends to the
order of vanishing of `f` at `s`. -/
theorem tendsto_sub_mul_logDeriv {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s)
    (hf' : analyticOrderAt f s ≠ ⊤) :
    Tendsto (fun z => (z - s) * logDeriv f z) (𝓝[≠] s) (𝓝 (analyticOrderNatAt f s : ℂ)) := by
  set n := analyticOrderNatAt f s
  obtain ⟨g, hg, hgs, hfg⟩ : ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧
      f =ᶠ[𝓝 s] fun z => (z - s) ^ n • g z :=
    hf.analyticOrderAt_eq_natCast.1 (Nat.cast_analyticOrderNatAt hf').symm
  have hc : ContinuousAt (logDeriv g) s := (hg.deriv.div hg hgs).continuousAt
  have h0 : Tendsto (fun z => (z - s) * logDeriv g z) (𝓝 s) (𝓝 0) := by
    simpa using (tendsto_sub_nhds_zero_iff.2 tendsto_id).mul hc.tendsto
  have hlim : Tendsto (fun z => (n : ℂ) + (z - s) * logDeriv g z) (𝓝[≠] s) (𝓝 (n : ℂ)) := by
    simpa using (h0.mono_left nhdsWithin_le_nhds).const_add (n : ℂ)
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hfg.deriv, nhdsWithin_le_nhds hfg,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hgs),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin]
    with z hzd hz hgz hga (hzs : z ≠ s)
  have hzs' : z - s ≠ 0 := sub_ne_zero.2 hzs
  have hd : logDeriv f z = logDeriv (fun w : ℂ => (w - s) ^ n * g w) z := by
    simp only [logDeriv_apply, hz, hzd, smul_eq_mul]
  have hl : logDeriv (fun w : ℂ => w - s) z = 1 / (z - s) := by simp [logDeriv_apply]
  rw [hd, logDeriv_mul (f := fun w : ℂ => (w - s) ^ n) z (pow_ne_zero n hzs') hgz (by fun_prop)
    hga.differentiableAt, logDeriv_fun_pow (by fun_prop), hl, mul_add, mul_left_comm,
    mul_one_div_cancel hzs', mul_one]

section Entire

variable {N : ℕ} [NeZero N]

@[fun_prop]
theorem analyticAt_entireL (χ : DirichletCharacter ℂ N) (s : ℂ) : AnalyticAt ℂ (entL χ) s :=
  (entL_diff χ).analyticAt s

theorem analyticOrderAt_entireL_ne_top (χ : DirichletCharacter ℂ N) (s : ℂ) :
    analyticOrderAt (entL χ) s ≠ ⊤ := by
  intro h
  have h0 := (show AnalyticOnNhd ℂ (entL χ) Set.univ from fun z _ => analyticAt_entireL χ z
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ s)
    (analyticOrderAt_eq_top.1 h) (Set.mem_univ 2)
  exact entL_ne_zero χ (s := 2) (by norm_num) h0

theorem analyticOrderNatAt_entireL_eq_zero_iff (χ : DirichletCharacter ℂ N) (s : ℂ) :
    analyticOrderNatAt (entL χ) s = 0 ↔ entL χ s ≠ 0 := by
  rw [← (analyticAt_entireL χ s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_entireL_ne_top χ s), Nat.cast_eq_zero]

theorem tendsto_sub_mul_logDeriv_entireL (χ : DirichletCharacter ℂ N) (s : ℂ) :
    Tendsto (fun z => (z - s) * logDeriv (entL χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (entL χ) s : ℂ)) :=
  tendsto_sub_mul_logDeriv (analyticAt_entireL χ s) (analyticOrderAt_entireL_ne_top χ s)

end Entire

section Weight

theorem lambdaKResidueClass_nonneg (d : ℕ) [Fact d.Prime] (q n : ℕ) : 0 ≤ lamK d q n := by
  have hc : |(chiK d n : ℝ)| ≤ 1 := by
    by_cases h : ((n : ZMod d)) = 0
    · simp [chiK, h]
    · rcases quadraticChar_dichotomy h with h1 | h1 <;> simp [chiK, h1]
  rw [abs_le] at hc
  exact mul_nonneg (vonMangoldt.residueClass_nonneg (q := q) (1 : ZMod q) n) (by linarith)

theorem lambdaKResidueClass_le_two_mul_vonMangoldt {d : ℕ} [Fact d.Prime] {q : ℕ} (n : ℕ) :
    lamK d q n ≤ 2 * vonMangoldt n :=
  (le_abs_self _).trans (abs_lamK_le d n)

/-- `∑_{n ≤ N} Λ(n) / n ≤ 2 log N`, from `N / n ≤ 2 ⌊N / n⌋` and
`∑_{n ≤ N} Λ(n) ⌊N / n⌋ = log N!`. -/
theorem sum_vonMangoldt_div_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, vonMangoldt n / n ≤ 2 * Real.log N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hfloor (n : ℕ) (hn : n ∈ Ioc 0 N) : (N : ℝ) / n ≤ 2 * ((N / n : ℕ) : ℝ) := by
    obtain ⟨h0, h1⟩ := mem_Ioc.1 hn
    have h_one : (1 : ℝ) ≤ ((N / n : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos h1 h0
    have h_lt : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
      simpa [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((N : ℝ) / n)
    linarith
  have hchev : ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N / n : ℕ) : ℝ) =
      ∑ n ∈ Ioc 0 N, Real.log n := by
    rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
    simp [log_apply]
  have hlog : ∑ n ∈ Ioc 0 N, Real.log n ≤ N * Real.log N := by
    calc ∑ n ∈ Ioc 0 N, Real.log n ≤ ∑ _n ∈ Ioc 0 N, Real.log N := by
          refine sum_le_sum fun n hn => Real.log_le_log ?_ ?_
          · exact_mod_cast (mem_Ioc.1 hn).1
          · exact_mod_cast (mem_Ioc.1 hn).2
      _ = N * Real.log N := by simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine le_of_mul_le_mul_left ?_ hNpos
  calc (N : ℝ) * ∑ n ∈ Ioc 0 N, vonMangoldt n / n
      = ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N : ℝ) / n) := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ => by ring
    _ ≤ ∑ n ∈ Ioc 0 N, vonMangoldt n * (2 * ((N / n : ℕ) : ℝ)) :=
        sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hfloor n hn) vonMangoldt_nonneg
    _ = 2 * ∑ n ∈ Ioc 0 N, vonMangoldt n * ((N / n : ℕ) : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ => by ring
    _ ≤ N * (2 * Real.log N) := by
        rw [hchev]
        linarith

end Weight

section Mean

theorem analyticAt_logDerivMean_of_one_le_re (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] {s : ℂ}
    (hs : 1 ≤ s.re) : AnalyticAt ℂ (Gq d q) s :=
  analyticAt_Gq d q hs

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

theorem LSeries_lambdaKResidueClass_eq_add_logDerivMean (hd : d ≠ 2) (h_cop : q.Coprime d)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (lamK d q n : ℂ)) s = s / (φ q * (s - 1)) + Gq d q s :=
  LSeries_lamK d hd h_cop hs

theorem ofReal_re_logDerivMean_one (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ((Gq d q 1).re : ℂ) = Gq d q 1 :=
  Complex.ext (by simp) (by simp [Gq_one_im d hd h_cop])

/-- The residue of `G_q` at `ρ`: the mean over `ψ` of the twisted minus the untwisted orders. -/
theorem tendsto_sub_mul_logDerivMean (ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * Gq d q z) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entL ψ) ρ : ℂ)) / φ q)) := by
  have h_term (ψ : DirichletCharacter ℂ q) : Tendsto
      (fun z : ℂ ↦ (z - ρ) * (logDeriv (entL (quadTwist ψ d)) z - logDeriv (entL ψ) z))
      (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt (entL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entL ψ) ρ : ℂ)) := by
    simpa only [mul_sub] using
      (tendsto_sub_mul_logDeriv_entireL (quadTwist ψ d) ρ).sub
        (tendsto_sub_mul_logDeriv_entireL ψ ρ)
  have h_sub : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝[≠] ρ) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds
  have h_eq (z : ℂ) : (z - ρ) * Gq d q z =
      (∑ ψ : DirichletCharacter ℂ q, (z - ρ) *
        (logDeriv (entL (quadTwist ψ d)) z - logDeriv (entL ψ) z) - (z - ρ)) / φ q := by
    rw [Gq, ← mul_sum, mul_div_assoc', mul_sub, mul_one]
  simpa only [h_eq, sub_zero] using
    ((tendsto_finsetSum univ fun ψ _ ↦ h_term ψ).sub h_sub).div_const (φ q : ℂ)

end Mean

end AegisOmega.ZLShim

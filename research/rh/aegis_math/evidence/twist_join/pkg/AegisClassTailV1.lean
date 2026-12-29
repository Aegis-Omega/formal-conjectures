/-
AEGIS Ω · Uniform supply of primes in a fixed invertible residue class.
The first Mertens estimate is obtained by elementary convolution and the
AEGIS TWIST-01 bound, using Mathlib's nonvanishing at 1 only.
-/
import FormalConjecturesUtil.AegisQ20.AegisPolyaVinogradovV1

set_option maxHeartbeats 345000
noncomputable section
namespace AegisOmega.ClassSupply
open Finset Filter Topology DirichletCharacter

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def pv (q : ℕ) : ℝ := 2 * √q * (1 + Real.log q) + 1

omit [NeZero q] in
lemma rangeIoc {E : Type*} [AddCommMonoid E] (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ range (n+1), f k = (∑ k ∈ Ioc 0 n, f k) + f 0 := by
  rw [sum_Ioc_add_eq_sum_Icc (Nat.zero_le n)]
  congr 1
  ext k
  simp

lemma pv_pos : 0 < pv q := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  unfold pv
  have := Real.log_nonneg h
  positivity

lemma bounded (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range (n+1), χ k‖ ≤ pv q := by
  rw [rangeIoc (fun k => χ k)]
  exact (norm_add_le _ _).trans (add_le_add (Twist.polya_vinogradov hχ n) (χ.norm_le_one _))

lemma by_parts {B : ℝ} (hC : 0 < B) (g : ℕ → ℂ)
    (gB : ∀ i : ℕ, ‖∑ k ∈ range (i+1), g k‖ ≤ B) (w : ℕ → ℝ) {m : ℕ}
    (h₀ : ∀ i, m < i → 0 ≤ w i)
    (hm : ∀ i j, m < i → i ≤ j → w j ≤ w i) (n : ℕ) :
    ‖∑ i ∈ Ioc m n, w i • g i‖ ≤ 2 * B * w (m+1) := by
  have hw := h₀ (m+1) (by omega)
  rcases le_or_gt n m with hn|hn
  · rw [Ioc_eq_empty_of_le hn,sum_empty,norm_zero]
    positivity
  rw [sum_Ioc_by_parts w g hn]
  refine (norm_sub_le _ _).trans ?_
  have chunk (i j : ℕ) (hi : m < i) :
      ‖w i • ∑ k ∈ range (j+1), g k‖ ≤ w i * B := by
    rw [norm_smul, Real.norm_of_nonneg (h₀ i hi)]
    exact mul_le_mul_of_nonneg_left (gB j) (h₀ i hi)
  have e : Ioc m (n-1) = Ico (m+1) n := by
    ext; simp; omega
  have comp : ‖∑ i ∈ Ioc m (n-1), (w (i+1) - w i) • ∑ k ∈ range (i+1), g k‖ ≤
      (w (m+1) - w n) * B := by
    rw [e]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i ∈ Ico (m+1) n, (-(w (i+1) - w i)) * B := by
        refine sum_le_sum fun i hi => ?_
        have ht := sub_nonpos.mpr (hm i (i+1) (mem_Ico.mp hi).1 (Nat.le_succ _))
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos ht]
        exact mul_le_mul_of_nonneg_left (gB i) (neg_nonneg.mpr ht)
      _ = _ := by
        rw [← sum_mul, sum_neg_distrib, sum_Ico_sub w hn, neg_sub]
  have hn' := chunk n n hn
  have hm' := chunk (m+1) m (Nat.lt_succ_self _)
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add hn' hm')) comp).trans_eq ?_
  ring

def partialL (χ : DirichletCharacter ℂ q) (n : ℕ) (s : ℝ) :=
  ∑ i ∈ Ioc 0 n, ((i:ℝ)^s)⁻¹ • (χ i : ℂ)

lemma conv (χ : DirichletCharacter ℂ q) {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n => partialL χ n s) atTop (𝓝 (χ.LFunction s)) := by
  have hr : 1 < (s:ℂ).re := hs
  rw [LFunction_eq_LSeries χ hr]
  have h := (LSeriesSummable_of_one_lt_re χ hr).hasSum.tendsto_sum_nat
  apply (h.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with n
  simp only [Function.comp_apply, rangeIoc, LSeries.term_zero, add_zero,partialL]
  refine sum_congr rfl fun i hi => ?_
  rw [LSeries.term_of_ne_zero (mem_Ioc.mp hi).1.ne', Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]

lemma truncated (hχ : χ ≠ 1) (m : ℕ) {s : ℝ} (hs : 1 < s) :
    ‖χ.LFunction s - partialL χ m s‖ ≤ 2 * pv q * ((m:ℝ)+1)⁻¹ := by
  apply le_of_tendsto ((conv χ hs).sub_const (partialL χ m s)).norm
  filter_upwards [eventually_ge_atTop m] with n hn
  have eq : partialL χ n s - partialL χ m s =
      ∑ i ∈ Ioc m n, ((i:ℝ)^s)⁻¹ • (χ i : ℂ) := by
    unfold partialL
    rw [← sum_Ioc_consecutive _ (Nat.zero_le m) hn,add_sub_cancel_left]
  rw [eq]
  refine (by_parts pv_pos (fun i => χ i) (bounded hχ) (fun i => ((i:ℝ)^s)⁻¹) (m:=m) (fun _ _ => by positivity) ?_ n).trans ?_
  · intro i j hi h
    have hi0 : 0 < i := by omega
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h)
      (by linarith))
  · have := pv_pos (q:=q)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    exact inv_anti₀ (by positivity) (Real.self_le_rpow_of_one_le (by simp) hs.le)

lemma at_one (hχ : χ ≠ 1) (m : ℕ) :
    ‖χ.LFunction 1 - ∑ i ∈ Ioc 0 m, χ i / (i:ℂ)‖ ≤ 2 * pv q / ((m:ℝ)+1) := by
  have hL : Tendsto (fun s : ℝ => χ.LFunction s) (𝓝[>] 1) (𝓝 (χ.LFunction 1)) := by
    have h := (differentiableAt_LFunction χ 1 (.inr hχ)).continuousAt
    exact h.tendsto.comp (by simpa using
      (Complex.continuous_ofReal.continuousWithinAt (s:=Set.Ioi 1) (x:=(1:ℝ))).tendsto)
  have hP : Tendsto (partialL χ m) (𝓝[>] 1) (𝓝 (∑ i ∈ Ioc 0 m, χ i / (i:ℂ))) := by
    unfold partialL
    apply tendsto_finsetSum
    intro i hi
    have hi' := (mem_Ioc.mp hi).1
    have h : ContinuousAt (fun s : ℝ => ((i:ℝ)^s)⁻¹ • (χ i:ℂ)) 1 := by
      fun_prop (disch := positivity)
    simpa only [Real.rpow_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_eq_div] using h.continuousWithinAt (s:=Set.Ioi 1) |>.tendsto
  rw [div_eq_mul_inv]
  exact le_of_tendsto (hL.sub hP).norm (eventually_nhdsWithin_of_forall fun s hs =>
    truncated hχ m hs)

#print axioms at_one
end AegisOmega.ClassSupply

/-
AEGIS Ω · Uniform supply of primes in a fixed invertible residue class.
The first Mertens estimate is obtained by elementary convolution and the
AEGIS TWIST-01 bound, using Mathlib's nonvanishing at 1 only.
-/
import AegisClassTailV1

set_option maxHeartbeats 1300000
noncomputable section
namespace AegisOmega.ClassSupply
open Finset Filter Topology DirichletCharacter ArithmeticFunction

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def chiH (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 X, χ n / (n:ℂ)

def wsum (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ d ∈ Ioc 0 X, χ d * (vonMangoldt d : ℂ) / d

def lsum (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ Ioc 0 X, (Real.log n / (n:ℝ)) • (χ n : ℂ)

/- Keep the signs of the character until after the full divisor sum. -/
omit [NeZero q] in
theorem convolve (χ : DirichletCharacter ℂ q) (X : ℕ) :
    lsum χ X = ∑ d ∈ Ioc 0 X, χ d * (vonMangoldt d:ℂ) / d * chiH χ (X/d) := by
  have divs (n : ℕ) (hn : n ∈ Ioc 0 X) : n.divisors = (Ioc 0 X).filter (· ∣ n) := by
    have h := mem_Ioc.mp hn
    ext d
    simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
    exact ⟨fun ⟨ha,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos ha h.1, (Nat.le_of_dvd h.1 ha).trans h.2⟩,ha⟩,
      fun ⟨_,ha⟩ => ⟨ha,h.1.ne'⟩⟩
  calc
    _ = ∑ n ∈ Ioc 0 X, ∑ d ∈ Ioc 0 X, if d ∣ n then (vonMangoldt d:ℂ) * (χ n / n) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter, ← divs n hn, ← sum_mul, ← Complex.ofReal_sum, vonMangoldt_sum,
        Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, Twist.sum_filter_dvd_eq (mem_Ioc.mp hd).1, chiH, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [Nat.cast_mul,map_mul,div_eq_mul_inv,mul_inv_rev]
      ring

lemma lsum_bound (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ‖lsum χ X‖ ≤ C := by
  let w (n : ℕ) := Real.log n / n
  have hp := pv_pos (q:=q)
  have hw (i : ℕ) (hi : 2 < i) : 0 ≤ w i :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ i by omega))) (by positivity)
  have ha (i j : ℕ) (hi : 2 < i) (hj : i ≤ j) : w j ≤ w i := by
    have h₁ : Real.exp 1 ≤ (i:ℝ) := Real.exp_one_lt_d9.le.trans (by
      have h₃ : (3:ℝ) ≤ i := by exact_mod_cast hi
      linarith)
    have h₂ : (i:ℝ) ≤ j := by exact_mod_cast hj
    exact Real.log_div_self_antitoneOn h₁ (h₁.trans h₂) h₂
  let C := ∑ k ∈ range 3, ‖lsum χ k‖
  have hc : 0 ≤ C := sum_nonneg (fun _ _ => norm_nonneg _)
  have hC (k : ℕ) (hk : k ≤ 2) : ‖lsum χ k‖ ≤ C :=
    single_le_sum (f:=fun n => ‖lsum χ n‖) (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega))
  have := hw 3 (by norm_num)
  refine ⟨C+2*pv q*w 3, by positivity,fun X => ?_⟩
  rcases le_or_gt X 2 with ht|ht
  · exact (hC _ ht).trans (le_add_of_nonneg_right (by positivity))
  unfold lsum
  rw [← sum_Ioc_consecutive _ (Nat.zero_le 2) ht.le]
  exact (norm_add_le _ _).trans (add_le_add (hC 2 le_rfl)
    (by_parts hp (fun i => χ i) (bounded hχ) w hw ha X))

def chev : ℝ := Real.log 4 + 4

lemma mass (X : ℕ) : ∑ d ∈ Ioc 0 X, vonMangoldt d ≤ chev * X := by
  simpa only [Chebyshev.psi,Nat.floor_natCast,chev] using
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) X)

/-- Floor cut. The loss is proportional to Λ(d)/X and sums to a constant. -/
lemma local_error (hχ : χ ≠ 1) {d X : ℕ} (hd : d ∈ Ioc 0 X) :
    ‖χ d * (vonMangoldt d:ℂ) / d * (χ.LFunction 1 - chiH χ (X/d))‖ ≤
      vonMangoldt d * (2 * pv q / X) := by
  obtain ⟨h0,h1⟩ := mem_Ioc.mp hd
  have hp := pv_pos (q:=q)
  have hΛ := vonMangoldt_nonneg (n:=d)
  have hx : 0 < X := h0.trans_le h1
  have hd' : (0:ℝ) < d := by positivity
  have hf : (X:ℝ) / d < ((X/d:ℕ):ℝ) + 1 := by
    simpa [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((X:ℝ) / d)
  rw [norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hΛ,
    Complex.norm_natCast]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (χ.norm_le_one _) hΛ) hd'.le)
    (at_one hχ (X/d)) (norm_nonneg _) (by positivity)).trans ?_
  rw [one_mul, div_mul_div_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by rw [mul_comm]; exact ((div_lt_iff₀ hd').mp hf).le)

theorem nonprincipal (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ‖wsum χ X‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := lsum_bound hχ
  have hp := pv_pos (q:=q)
  have hl := norm_pos_iff.mpr (LFunction_apply_one_ne_zero hχ)
  have hc : 0 ≤ chev := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  refine ⟨(C+chev*(2*pv q))/‖χ.LFunction 1‖,by positivity, fun X => ?_⟩
  rw [le_div_iff₀ hl,← norm_mul]
  rcases X.eq_zero_or_pos with rfl|hx
  · simpa [wsum] using (show 0 ≤ C+chev*(2*pv q) by positivity)
  calc
    _ ≤ ‖lsum χ X‖ + ‖wsum χ X * χ.LFunction 1 - lsum χ X‖ := by
      simpa only [add_sub_cancel] using norm_add_le (lsum χ X) (wsum χ X * χ.LFunction 1 - lsum χ X)
    _ ≤ _ := by
      refine add_le_add (h X) ?_
      rw [wsum,sum_mul,convolve,← sum_sub_distrib]
      simp_rw [← mul_sub]
      apply (norm_sum_le _ _).trans
      apply (sum_le_sum (fun d hd => local_error hχ hd)).trans
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (mass X) (by positivity)).trans_eq (by
        have : (X:ℝ) ≠ 0 := by positivity
        field_simp)
#print axioms nonprincipal
end AegisOmega.ClassSupply

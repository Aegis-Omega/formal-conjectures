/-
AEGIS Ω · Uniform supply of primes in a fixed invertible residue class.
The first Mertens estimate is obtained by elementary convolution and the
AEGIS TWIST-01 bound, using Mathlib's nonvanishing at 1 only.
-/
import AegisClassMertensV1

set_option maxHeartbeats 1200000
noncomputable section
namespace AegisOmega.ClassSupply
open Finset DirichletCharacter ArithmeticFunction
open scoped Classical

variable {q : ℕ} [NeZero q] {a : ZMod q} {Y X : ℕ}

def progress (a : ZMod q) (Y X : ℕ) : Finset ℕ :=
  (Ioc Y X).filter fun p => p.Prime ∧ (p : ZMod q) = a

def pr (a : ZMod q) (Y X : ℕ) : ℝ :=
  ∑ p ∈ progress a Y X, vonMangoldt p / p

def packet (χ : DirichletCharacter ℂ q) (Y X : ℕ) : ℂ :=
  ∑ n ∈ Ioc Y X, χ n * (vonMangoldt n:ℂ) / n

def allMass (a : ZMod q) (Y X : ℕ) : ℝ :=
  ∑ n ∈ Ioc Y X, vonMangoldt.residueClass a n / n

omit [NeZero q] in
lemma le_all (a : ZMod q) (Y X : ℕ) : allMass a Y X ≤ pr a Y X + powerLoss := by
  rw [pr,progress,sum_filter]
  apply le_trans _ (add_le_add le_rfl (loss (Ioc Y X)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  by_cases hn : n.Prime
  · by_cases hn' : (n : ZMod q) = a <;>
      simp [powers, hn, hn', vonMangoldt.residueClass, Set.indicator]
  · simp only [hn, false_and, if_false, zero_add, powers]
    exact div_le_div_of_nonneg_right (vonMangoldt.residueClass_le a n) (by positivity)

lemma main_bound (hy : q ≤ Y) (hx : Y ≤ X) :
    full X - full Y ≤ (packet (1 : DirichletCharacter ℂ q) Y X).re + powerLoss := by
  rw [full,full, ← sum_Ioc_consecutive _ (Nat.zero_le Y) hx, add_sub_cancel_left,
    packet,Complex.re_sum]
  apply le_trans _ (add_le_add le_rfl (loss (Ioc Y X)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hq : q < n := hy.trans_lt (mem_Ioc.mp hn).1
  by_cases ht : IsUnit (n:ZMod q)
  · rw [MulChar.one_apply ht,one_mul,←Complex.ofReal_natCast,←Complex.ofReal_div,Complex.ofReal_re]
    exact le_add_of_nonneg_right (powers_pos _)
  have hnp : ¬n.Prime := by
    intro hp
    apply ht
    exact (ZMod.isUnit_iff_coprime _ _).mpr <| hp.coprime_iff_not_dvd.mpr
      (fun hd => hq.not_ge (Nat.le_of_dvd (NeZero.pos q) hd))
  simp [MulChar.map_nonunit _ ht, powers,hnp]

lemma fourier (ha : IsUnit a) (Y X : ℕ) :
    (q.totient : ℂ) * (allMass a Y X : ℂ) =
    ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * packet χ Y X := by
  simp only [allMass,packet,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_natCast,mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun n _ => ?_
  rw [vonMangoldt.residueClass_apply ha, ← mul_div_assoc, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'),
    one_mul,sum_div]
  exact sum_congr rfl fun χ _ => by ring

theorem discrepancy (ha : IsUnit a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y X : ℕ, q ≤ Y → Y ≤ X →
      full X - full Y ≤ (q.totient : ℝ) * pr a Y X + B := by
  have hb : ∀ χ : DirichletCharacter ℂ q, ∃ C : ℝ, 0 ≤ C ∧
      (χ ≠ 1 → ∀ n : ℕ, ‖wsum χ n‖ ≤ C) := by
    intro χ
    by_cases e : χ = 1
    · exact ⟨0, le_rfl, fun h => (h e).elim⟩
    obtain ⟨C,hC,h⟩ := nonprincipal e
    exact ⟨C,hC,fun _ => h⟩
  choose C hC hc using hb
  let S := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have hp : 0 ≤ ∑ χ ∈ S, 2*C χ := sum_nonneg fun χ _ => mul_nonneg (by norm_num) (hC χ)
  have hl := loss_nonneg
  refine ⟨(q.totient:ℝ)*powerLoss + powerLoss + ∑ χ ∈ S, 2*C χ, by positivity,
    fun Y X hy hx => ?_⟩
  let F (χ : DirichletCharacter ℂ q) := χ a⁻¹ * packet χ Y X
  have hh : ‖∑ χ ∈ S, F χ‖ ≤ ∑ χ ∈ S, 2*C χ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
    have hu := hc χ (mem_erase.mp hχ).1
    have e : packet χ Y X = wsum χ X - wsum χ Y := by
      rw [packet,wsum,wsum,← sum_Ioc_consecutive _ (Nat.zero_le Y) hx,add_sub_cancel_left]
    unfold F
    rw [norm_mul,e]
    apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hu X) (hu Y))
  have he := fourier ha Y X
  change _ = ∑ χ, F χ at he
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q))] at he
  have he' := congrArg Complex.re he
  change _ = (F 1 + ∑ χ ∈ S, F χ).re at he'
  have hunit : IsUnit a⁻¹ := isUnit_iff_exists_inv.mpr ⟨a, ZMod.inv_mul_of_unit a ha⟩
  have ef : F 1 = packet (1 : DirichletCharacter ℂ q) Y X := by simp only [F,MulChar.one_apply hunit,one_mul]
  rw [ef,Complex.add_re,←Complex.ofReal_natCast,←Complex.ofReal_mul,Complex.ofReal_re] at he'
  have hr := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hh)
  linarith only [main_bound hy hx, hr, he', mul_le_mul_of_nonneg_left
    (le_all a Y X) (Nat.cast_nonneg (α:=ℝ) q.totient)]

theorem mertens_lower (ha : IsUnit a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y X : ℕ, q ≤ Y → Y ≤ X →
      Real.log X - Real.log Y ≤ (q.totient : ℝ) * pr a Y X + B := by
  obtain ⟨C,hC,h⟩ := discrepancy ha
  have : 0 ≤ chev := add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  refine ⟨C+1+chev, by positivity, fun Y X hy hx => ?_⟩
  have py := (NeZero.pos q).trans_le hy
  linarith only [h Y X hy hx,(first X (py.trans_le hx)).1,(first Y py).2]

#print axioms discrepancy
#print axioms mertens_lower
end AegisOmega.ClassSupply

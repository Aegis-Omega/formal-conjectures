/-
AEGIS Ω · Weighted Pure. The CRT columns and reciprocity are from
AEGIS-Pure-2712. The common index is chosen after summing the row energies.
-/
import AegisDyadicPureV1

noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset

def support (P : Finset ℕ) (U : ℕ) : Prop := ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ U

def budget (P : Finset ℕ) (M U : ℕ) : ℝ := (M:ℝ) + P.card * (U:ℝ)^2

def pairBound (P : Finset ℕ) (M U : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ p ∈ P, ∀ r ∈ P, |∑ n ∈ range M, symbol p (f n) * symbol r (f n)| ≤
      (if r=p then (M:ℝ) else 0) + (U:ℝ)^2

variable {P : Finset ℕ} {M U : ℕ} {f : ℕ → ℕ}

lemma straight (hP : support P U) : pairBound P M U id := by
  intro p hp r hr
  obtain ⟨pp,po,pu⟩ := hP p hp
  obtain ⟨rp,_,ru⟩ := hP r hr
  by_cases he : r = p
  · rw [if_pos he]
    exact (short_block pp rp M).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [if_neg he,zero_add,sq]
  exact (off_diag pp rp po (Ne.symm he) M).trans (by gcongr)

theorem gram_real (a : ℕ → ℝ) :
    ∑ n ∈ range M, (∑ p ∈ P, a p * symbol p (f n))^2 =
      ∑ p ∈ P, ∑ r ∈ P, a p * a r *
        ∑ n ∈ range M, symbol p (f n) * symbol r (f n) := by
  simp_rw [pow_two,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun n _ => by ring

lemma weighted_real (h : pairBound P M U f) (a : ℕ → ℝ) :
    ∑ n ∈ range M, (∑ p ∈ P, a p * symbol p (f n))^2 ≤
      budget P M U * ∑ p ∈ P, a p ^ 2 := by
  rw [gram_real]
  calc
    _ ≤ ∑ p ∈ P, ∑ r ∈ P, ((if r=p then (M:ℝ) * a p^2 else 0) +
          |a p| * |a r| * (U:ℝ)^2) := by
      refine sum_le_sum fun p hp => sum_le_sum fun r hr => ?_
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      apply (mul_le_mul_of_nonneg_left (h p hp r hr) (by positivity)).trans
      rw [mul_add]
      split_ifs with he
      · subst r
        rw [← sq, sq_abs]
        exact le_of_eq (by ring)
      · simp
    _ = (M:ℝ) * ∑ p ∈ P, a p ^ 2 +
          (∑ p ∈ P, |a p|)^2 * (U:ℝ)^2 := by
      simp_rw [sum_add_distrib]
      congr 1
      · rw [mul_sum]
        exact sum_congr rfl fun p hp => by simp [hp]
      · rw [sq (∑ p ∈ P, |a p|), sum_mul_sum]
        simp_rw [sum_mul]
    _ ≤ (M:ℝ) * ∑ p ∈ P, a p ^ 2 +
          (P.card * ∑ p ∈ P, a p ^ 2) * (U:ℝ)^2 := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      simpa only [sq_abs] using sq_sum_le_card_mul_sum_sq (s:=P) (f:=fun p => |a p|)
    _ = _ := by unfold budget; ring

lemma weighted_complex (h : pairBound P M U f) (a : ℕ → ℂ) :
    ∑ n ∈ range M, ‖∑ p ∈ P, a p * (symbol p (f n):ℂ)‖^2 ≤
      budget P M U * ∑ p ∈ P, ‖a p‖ ^ 2 := by
  have e (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  simp only [e,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,sum_add_distrib,mul_add]
  exact add_le_add (weighted_real h (fun p => (a p).re))
    (weighted_real h (fun p => (a p).im))

#print axioms gram_real
#print axioms weighted_complex
end AegisOmega.KernelMean.Packet.Dyadic

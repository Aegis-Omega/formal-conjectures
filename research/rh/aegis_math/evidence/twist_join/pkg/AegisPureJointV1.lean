/-
AEGIS Ω · Weighted Pure. The CRT columns and reciprocity are from
AEGIS-Pure-2712. The common index is chosen after summing the row energies.
-/
import AegisPureStrideV1

noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset

variable {ι : Type*} (J : Finset ι) {P D : Finset ℕ} {U M d : ℕ}
    (a : ι → ℕ → ℂ)

/-- This sign is common to all rows and all d congruent to 3 modulo 4. -/
def sgn (p : ℕ) : ℂ := if p % 4 = 1 then 1 else -1

def rows (J : Finset ι) (P : Finset ℕ) (a : ι → ℕ → ℂ) (d : ℕ) : ℝ :=
  ∑ j ∈ J, ‖∑ p ∈ P, a j p * (symbol d p : ℂ)‖^2

def trace (J : Finset ι) (P : Finset ℕ) (a : ι → ℕ → ℂ) : ℝ :=
  ∑ j ∈ J, ∑ p ∈ P, ‖a j p‖^2

def probes (J : Finset ι) (P : Finset ℕ) (a : ι → ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ J, ‖∑ p ∈ P, (a j p * sgn p) * (symbol p n : ℂ)‖^2

lemma nonneg (P : Finset ℕ) : 0 ≤ trace J P a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma via_sign (hs : support P U) (hd : d.Prime) (hr : d % 4 = 3) :
    rows J P a d = probes J P a d := by
  refine sum_congr rfl fun j _ => ?_
  congr 2
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨pp,po,_⟩ := hs p hp
  rw [reflect_at pp po hd (by omega)]
  by_cases h : p % 4 = 1 <;> simp [h,hr,sgn]

lemma probe_sum {f : ℕ → ℕ} (h : pairBound P M U f) :
    ∑ n ∈ range M, probes J P a (f n) ≤ budget P M U * trace J P a := by
  unfold probes trace
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have e (p : ℕ) : ‖a j p * sgn p‖ = ‖a j p‖ := by
    unfold sgn
    split <;> simp
  simpa only [e] using weighted_complex h (fun p => a j p * sgn p)

lemma rows_sum {f t : ℕ → ℕ} (hP : support P U) (hf : pairBound P M U f)
    (hd : ∀ d ∈ D, d.Prime ∧ d % 4 = 3 ∧ t d < M ∧ f (t d) = d) :
    ∑ d ∈ D, rows J P a d ≤ budget P M U * trace J P a := by
  have hi : Set.InjOn t D := by
    intro x hx y hy e
    exact (hd x hx).2.2.2.symm.trans ((congrArg f e).trans (hd y hy).2.2.2)
  calc
    _ = ∑ n ∈ D.image t, probes J P a (f n) := by
      rw [sum_image hi]
      refine sum_congr rfl fun d h => ?_
      rw [(hd d h).2.2.2]
      exact via_sign J a hP (hd d h).1 (hd d h).2.1
    _ ≤ ∑ n ∈ range M, probes J P a (f n) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨d,hd',rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (hd d hd').2.2.1
      · exact fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _
    _ ≤ _ := probe_sum J a hf

def classPool (U : ℕ) : Finset ℕ :=
  (Ioc U (U^4)).filter fun d => d.Prime ∧ d % 18480 = 9239

lemma mem_pool_iff : d ∈ classPool U ↔ U < d ∧ d ≤ U^4 ∧ d.Prime ∧ d % 18480 = 9239 := by
  simp only [classPool,mem_filter,mem_Ioc,and_assoc]

lemma class_sum (hs : support P U) (hd : D ⊆ classPool U) :
    ∑ d ∈ D, rows J P a d ≤ budget P (U^4+1) U * trace J P a := by
  refine rows_sum J a (t:=id) hs (straight hs) ?_
  intro d hv
  obtain ⟨_,ht,hp,hr⟩ := mem_pool_iff.mp (hd hv)
  exact ⟨hp,by omega,Nat.lt_succ_of_le ht,rfl⟩

lemma class_sum_short (hs : support P U) (hd : D ⊆ classPool U) :
    ∑ d ∈ D, rows J P a d ≤ budget P (U^4 / 4+1) U * trace J P a := by
  refine rows_sum J a (t:=fun d => d/4) hs (stride_four hs) ?_
  intro d hv
  obtain ⟨_,ht,hp,hr⟩ := mem_pool_iff.mp (hd hv)
  exact ⟨hp,by omega,by omega,by omega⟩

lemma common_of_sum {C : ℝ} (hd : D.Nonempty)
    (hs : ∑ d ∈ D, rows J P a d ≤ (D.card:ℝ) * C) :
    ∃ d ∈ D, rows J P a d ≤ C :=
  exists_le_of_sum_le (g:=fun _ => C) hd (by simpa only [sum_const, nsmul_eq_mul] using hs)

/-- Literal requested constant. The same d is used in the entire outer sum. -/
theorem common_prime (hs : support P U) (hD : (classPool U).Nonempty) :
    ∃ d : ℕ, ∃ hd : d.Prime, U < d ∧ d ≤ U^4 ∧ d % 18480 = 9239 ∧
      (∑ j ∈ J, ‖∑ p ∈ P, a j p * ((@legendreSym d ⟨hd⟩ p : ℤ) : ℂ)‖^2) ≤
        ((U:ℝ)^4 + 1 + P.card * (U:ℝ)^2) / (classPool U).card *
          ∑ j ∈ J, ∑ p ∈ P, ‖a j p‖^2 := by
  have hp : (0:ℝ) < (classPool U).card := by exact_mod_cast card_pos.mpr hD
  have he : (classPool U).card *
      (budget P (U^4+1) U / (classPool U).card * trace J P a) =
      budget P (U^4+1) U * trace J P a := by
    rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
  obtain ⟨d,h,hx⟩ := common_of_sum J a hD ((class_sum J a hs (Subset.refl _)).trans_eq he.symm)
  obtain ⟨hl,hu,hd,hr⟩ := mem_pool_iff.mp h
  let _ : Fact d.Prime := ⟨hd⟩
  refine ⟨d,hd,hl,hu,hr,?_⟩
  simpa only [rows,symbol_at,budget,trace,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    Complex.ofReal_intCast] using hx

#print axioms class_sum_short
#print axioms common_prime
end AegisOmega.KernelMean.Packet.Dyadic

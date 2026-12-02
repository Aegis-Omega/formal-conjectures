import Hfin1500SampleBindings

open scoped BigOperators
open Finset
open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSMomentBasisV1

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option exponentiation.threshold 600

/-- The integer generator uses 721 frequencies and 719 stencil columns. -/
abbrev freq : Finset ℤ := Icc (-360) 360

def center (i : Fin 719) : ℤ := (i.val : ℤ) - 359

def weight (i : Fin 719) (n : ℤ) : ℂ :=
  if n ∈ sinSqSupport (center i) then sinSqWeight (center i) n else 0

theorem support_subset (i : Fin 719) : sinSqSupport (center i) ⊆ freq := by
  intro n hn
  have hi := i.isLt
  simp only [sinSqSupport, center, mem_insert, mem_singleton] at hn
  simp only [freq, mem_Icc]
  omega

theorem lowFreq_eq_freq : lowFreq (fun i => sinSqSupport (center i)) = freq := by
  ext n
  simp only [lowFreq, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact support_subset i hi
  · intro hn
    simp only [freq, mem_Icc] at hn
    by_cases h : n = -360
    · exact ⟨⟨0, by decide⟩, by simp [h, sinSqSupport, center]⟩
    by_cases h' : n = 360
    · exact ⟨⟨718, by decide⟩, by simp [h', sinSqSupport, center]⟩
    let i : Fin 719 := ⟨(n + 359).toNat, by omega⟩
    refine ⟨i, ?_⟩
    simp only [sinSqSupport, center, mem_insert, mem_singleton]
    dsimp [i]
    omega

/-- The lattice column at i has nodes i-360, i-359, i-358.
The integer stencil is four times the normalized sin² weights. -/
theorem stencil (i : Fin 719) (g : ℤ → ℂ) :
    -g ((i.val : ℤ) - 360) + 2 * g ((i.val : ℤ) - 359) - g ((i.val : ℤ) - 358) =
      4 * ∑ n ∈ freq, weight i n * g n := by
  have hsum : ∑ n ∈ sinSqSupport (center i), weight i n * g n =
      ∑ n ∈ freq, weight i n * g n :=
    sum_subset (support_subset i) (fun n _ hn => by simp [weight, hn])
  rw [← hsum]
  have e : ∑ n ∈ sinSqSupport (center i), weight i n * g n =
      ∑ n ∈ sinSqSupport (center i), sinSqWeight (center i) n * g n :=
    sum_congr rfl (fun n hn => by simp [weight, hn])
  rw [e]
  have h₁ : center i - 1 ∉ ({center i, center i + 1} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]; omega
  have h₂ : center i ∉ ({center i + 1} : Finset ℤ) := by simp
  simp only [sinSqSupport]
  rw [sum_insert h₁, sum_insert h₂, sum_singleton]
  have w₁ : sinSqWeight (center i) (center i - 1) = (-1 / 4 : ℂ) := by
    simp only [sinSqWeight, show center i - 1 ≠ center i by omega, if_false, true_or, if_true]
  have w₂ : sinSqWeight (center i) (center i) = (1 / 2 : ℂ) := by simp [sinSqWeight]
  have w₃ : sinSqWeight (center i) (center i + 1) = (-1 / 4 : ℂ) := by
    simp only [sinSqWeight, show center i + 1 ≠ center i by omega, if_false, or_true, if_true]
  rw [w₁, w₂, w₃]
  have e₁ : center i - 1 = (i.val : ℤ) - 360 := by unfold center; omega
  have e₃ : center i + 1 = (i.val : ℤ) - 358 := by unfold center; omega
  rw [e₁, e₃]
  unfold center
  ring

theorem stencil_on_complex_vector (c : Fin 719 → ℂ) (g : ℤ → ℂ) :
    (∑ i, c i * (-g ((i.val : ℤ) - 360) + 2 * g ((i.val : ℤ) - 359) -
      g ((i.val : ℤ) - 358))) =
      4 * ∑ n ∈ freq, (∑ i, c i * weight i n) * g n := by
  simp_rw [stencil]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun i _ => by ring

/-- Exact rational boxes exported from the archive for the two kernel samples. -/
theorem archive_boxes_match :
    AEGIS.CvSTauL138SampleV1.lo = (-160043862686474 : ℚ) / 2 ^ 48 ∧
    AEGIS.CvSTauL138SampleV1.hi = (-160043862686445 : ℚ) / 2 ^ 48 ∧
    AEGIS.CvSDiagL138ZeroSampleV1.lo = (-1535659972387395 : ℚ) / 2 ^ 48 ∧
    AEGIS.CvSDiagL138ZeroSampleV1.hi = (-1535659972387377 : ℚ) / 2 ^ 48 := by
  norm_num [AEGIS.CvSTauL138SampleV1.lo, AEGIS.CvSTauL138SampleV1.hi,
    AEGIS.CvSDiagL138ZeroSampleV1.lo, AEGIS.CvSDiagL138ZeroSampleV1.hi]

theorem certificate_scales (entry : ℚ) :
    (2 : ℚ) ^ 96 * (entry / 2 ^ 512) = (2 : ℚ) ^ 112 * (entry / 2 ^ 528) := by
  ring

open AEGIS.CvSGramTail2V1 AEGIS.CvSCrossCertV1

/-- Exact row budget in the convention of the 8/5 consumer, now specialised
to the archive dimensions and the sharp tail at NP=1500. -/
def rowBudget (lam : (Fin 719 → ℂ) → Fin 719 → ℂ) (c : Fin 719 → ℂ) : ℝ :=
  let S := fun i => sinSqSupport (center i)
  let β := fun i => sinSqWeight (center i)
  let a := lowCoeff (13 / 8) S β c
  (∑ j ∈ Icc (-1500 : ℤ) 1500,
    ‖crossRow 5 (13 / 8) (lowFreq S) a j - ∑ i, lam c i * atomRow (13 / 8) S β i j‖ ^ 2) +
    gramTail2 5 (13 / 8) (lowFreq S) a 19 (7 / 5) 1500

theorem hfin_exactBudget (lam : (Fin 719 → ℂ) → Fin 719 → ℂ) :
    Hfin 5 center 19 (7 / 5) lam (rowBudget lam) := by
  exact fun _ => le_rfl

theorem hfin_brow63_iff (lam : (Fin 719 → ℂ) → Fin 719 → ℂ) :
    Hfin 5 center 19 (7 / 5) lam (brow63 5 center) ↔
      ∀ c, rowBudget lam c ≤ brow63 5 center c := by
  exact Iff.rfl

end

end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.lowFreq_eq_freq
#print axioms AEGIS.Hfin1500Binding.stencil_on_complex_vector

#print axioms AEGIS.Hfin1500Binding.archive_boxes_match
#print axioms AEGIS.Hfin1500Binding.certificate_scales
#print axioms AEGIS.Hfin1500Binding.hfin_exactBudget

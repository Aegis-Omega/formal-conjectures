import Hfin1500Projector

open Finset
open scoped BigOperators ComplexConjugate

namespace AEGIS.Hfin1500Binding

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

def wq (s : ℕ) : ℤ := if s = 1 then 2 else -1

def uvec (c : Fin 719 → ℂ) (n : ℤ) : ℂ := ∑ i, c i * weight i n

private theorem columnStencil (g : ℤ → ℂ) (i : Fin 719) :
    ∑ s ∈ range 3, (wq s : ℂ) * g ((i.val : ℤ) - 360 + s) =
      -g ((i.val : ℤ) - 360) + 2 * g ((i.val : ℤ) - 359) - g ((i.val : ℤ) - 358) := by
  simp only [sum_range_succ, sum_range_zero, zero_add, wq]
  norm_num
  have e1 : (i.val : ℤ) - 360 + 1 = (i.val : ℤ) - 359 := by omega
  have e2 : (i.val : ℤ) - 360 + 2 = (i.val : ℤ) - 358 := by omega
  rw [e1, e2]
  ring

private theorem reindex (c : Fin 719 → ℂ) (g : ℤ → ℂ) :
    ∑ i : Fin 719, c i * ∑ s ∈ range 3, (wq s : ℂ) * g ((i.val : ℤ) - 360 + s) =
      4 * ∑ n ∈ freq, uvec c n * g n := by
  simp_rw [columnStencil]
  exact stencil_on_complex_vector c g

private theorem reindex_conj (c : Fin 719 → ℂ) (g : ℤ → ℂ) :
    ∑ j : Fin 719, conj (c j) * ∑ t ∈ range 3, (wq t : ℂ) * g ((j.val : ℤ) - 360 + t) =
      4 * ∑ m ∈ freq, conj (uvec c m) * g m := by
  have h := reindex (fun j => conj (c j)) g
  have e : ∀ m, uvec (fun j => conj (c j)) m = conj (uvec c m) := by
    intro m
    simp only [uvec, map_sum, map_mul]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    simp only [weight, AEGIS.CvSMomentBasisV1.sinSqWeight]
    split_ifs <;> simp [map_div₀, map_neg, map_one, map_ofNat]
  simpa only [e] using h

/-- Port of the L118 double reindexing to the 719 columns of the NP=1500 matrix. -/
theorem double_reindex (c : Fin 719 → ℂ) (K : ℤ → ℤ → ℂ) :
    ∑ i : Fin 719, ∑ j : Fin 719, c i * conj (c j) *
      (∑ s ∈ range 3, ∑ t ∈ range 3, (wq s : ℂ) * (wq t : ℂ) *
        K ((i.val : ℤ) - 360 + s) ((j.val : ℤ) - 360 + t)) =
      16 * ∑ n ∈ freq, ∑ m ∈ freq, uvec c n * conj (uvec c m) * K n m := by
  have split : ∀ i : Fin 719, ∑ j : Fin 719, c i * conj (c j) *
      (∑ s ∈ range 3, ∑ t ∈ range 3, (wq s : ℂ) * (wq t : ℂ) *
        K ((i.val : ℤ) - 360 + s) ((j.val : ℤ) - 360 + t)) =
      c i * ∑ s ∈ range 3, (wq s : ℂ) *
        (4 * ∑ m ∈ freq, conj (uvec c m) * K ((i.val : ℤ) - 360 + s) m) := by
    intro i
    simp only [← reindex_conj c, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun t _ => ?_
    ring
  simp_rw [split]
  rw [reindex c (fun n => 4 * ∑ m ∈ freq, conj (uvec c m) * K n m)]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring

private theorem rank_one_sum (c : Fin 719 → ℂ) (G : ℂ) (a : Fin 719 → ℤ) :
    ∑ i : Fin 719, ∑ j : Fin 719, c i * conj (c j) * (G * a i * a j) =
      G * ((∑ i : Fin 719, c i * a i) * conj (∑ j : Fin 719, c j * a j)) := by
  simp only [map_sum, map_mul, map_intCast]
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The generator's integer `Pint` expression before the common denominator
2^528. Z is Zt, V0 and V1 are the Vt columns, and G0 and G1 are Gam. -/
def Pentry (Z : ℤ → ℤ → ℤ) (V0 V1 : ℤ → ℤ) (G0 G1 : ℤ) (i j : Fin 719) : ℤ :=
  2 ^ 212 * (∑ s ∈ range 3, ∑ t ∈ range 3,
    let n := (i.val : ℤ) - 360 + s
    let m := (j.val : ℤ) - 360 + t
    wq s * wq t * (archivePhi n * archivePhi m * Z n m)) -
    (G0 * archiveU V0 i * archiveU V0 j + G1 * archiveU V1 i * archiveU V1 j)

def projectedPairing (v : ℤ → ℤ) (c : Fin 719 → ℂ) : ℂ :=
  ∑ n ∈ freq, uvec c n * (archivePhi n * v n : ℤ)

/-- Port of the L118 Pform identity, retaining both rank-one corrections and
the exact integer multiplier used by the NP=1500 generator. -/
theorem Pform_eq (Z : ℤ → ℤ → ℤ) (V0 V1 : ℤ → ℤ) (G0 G1 : ℤ) (c : Fin 719 → ℂ) :
    (∑ i, ∑ j, c i * conj (c j) * (Pentry Z V0 V1 G0 G1 i j : ℂ)) =
      2 ^ 212 * (16 * ∑ n ∈ freq, ∑ m ∈ freq,
        uvec c n * conj (uvec c m) * (archivePhi n * archivePhi m * Z n m : ℤ)) -
      ((G0 : ℂ) * ((4 * projectedPairing V0 c) * conj (4 * projectedPairing V0 c)) +
        (G1 : ℂ) * ((4 * projectedPairing V1 c) * conj (4 * projectedPairing V1 c))) := by
  have e : ∀ i j : Fin 719, c i * conj (c j) * (Pentry Z V0 V1 G0 G1 i j : ℂ) =
      2 ^ 212 * (c i * conj (c j) *
        (∑ s ∈ range 3, ∑ t ∈ range 3, (wq s : ℂ) * (wq t : ℂ) *
          (archivePhi ((i.val : ℤ) - 360 + s) * archivePhi ((j.val : ℤ) - 360 + t) *
            Z ((i.val : ℤ) - 360 + s) ((j.val : ℤ) - 360 + t) : ℤ))) -
      c i * conj (c j) * ((G0 : ℂ) * archiveU V0 i * archiveU V0 j) -
      c i * conj (c j) * ((G1 : ℂ) * archiveU V1 i * archiveU V1 j) := by
    intro i j
    simp only [Pentry]
    push_cast
    ring
  simp only [e, Finset.sum_sub_distrib]
  rw [rank_one_sum, rank_one_sum]
  simp only [← Finset.mul_sum]
  rw [double_reindex c (fun n m => (archivePhi n * archivePhi m * Z n m : ℤ)),
    archiveU_apply, archiveU_apply]
  unfold projectedPairing uvec
  ring

open AEGIS.CvSMomentBasisV1 AEGIS.CvSLowBlockMatrixV1
open AEGIS.CvSCrossCertV1 AEGIS.CvSGramTail2V1

/-- Relate the coefficient vector in Pform to the same complex vector in the
analytic row consumer, before rounding the frequency multiplier. -/
theorem lowCoeff_eq_uvec_mul_mode (c : Fin 719 → ℂ) (n : ℤ) :
    lowCoeff (13 / 8) (fun i => sinSqSupport (center i)) (fun i => sinSqWeight (center i)) c n =
      uvec c n * (mode n : ℂ) := by
  have hmode : iw (13 / 8) n * iw (13 / 8) n - 1 / 4 = (mode n : ℂ) := by
    unfold mode iw
    push_cast
    linear_combination ((2 * (Real.pi : ℂ) * (n : ℂ) / ((13 : ℂ) / 8))^2) * Complex.I_sq
  unfold lowCoeff uvec
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [hmode, weight]
  split_ifs <;> ring


private def piSqMid : ℝ := 11651972255721781414236 / 2 ^ 70

def midMode (n : ℤ) : ℝ := (archivePhi n : ℝ) / (169 * 2 ^ 72)

private theorem piSqMid_bounds : |Real.pi ^ 2 - piSqMid| ≤ 1 / 2 ^ 63 ∧ 9 ≤ piSqMid := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have l : (3.14159265358979323846 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have u : Real.pi ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by nlinarith
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, by norm_num [piSqMid]⟩
  · norm_num [piSqMid] at l ⊢
    linarith
  · norm_num [piSqMid] at u ⊢
    linarith

private theorem midMode_eq (n : ℤ) :
    midMode n = -(256 / 169) * piSqMid * (n : ℝ)^2 - 1 / 4 := by
  unfold midMode archivePhi piSqMid
  push_cast
  ring

theorem mode_error (n : ℤ) : |mode n - midMode n| ≤ (1 / 10 ^ 19) * |midMode n| := by
  obtain ⟨hs, h9⟩ := piSqMid_bounds
  rw [midMode_eq]
  have hn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have e : mode n - (-(256 / 169) * piSqMid * (n : ℝ)^2 - 1 / 4) =
      -(256 / 169) * (n : ℝ)^2 * (Real.pi ^ 2 - piSqMid) := by
    unfold mode
    ring
  rw [e, abs_of_neg (show -(256 / 169) * piSqMid * (n : ℝ)^2 - 1 / 4 < 0 by nlinarith),
    abs_mul, abs_mul, abs_of_nonneg hn]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left hs hn]

/-- The archive's relative error θ on the actual low coefficients. -/
theorem lowCoeff_error (c : Fin 719 → ℂ) (n : ℤ) :
    ‖lowCoeff (13 / 8) (fun i => sinSqSupport (center i))
      (fun i => sinSqWeight (center i)) c n - uvec c n * (midMode n : ℂ)‖ ≤
      (1 / 10^19) * ‖uvec c n * (midMode n : ℂ)‖ := by
  rw [lowCoeff_eq_uvec_mul_mode, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul]
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ ‖uvec c n‖ * ((1 / 10^19) * |midMode n|) :=
      mul_le_mul_of_nonneg_left (mode_error n) (norm_nonneg _)
    _ = _ := by ring

/-- The proven indexed interface applied to the concrete projector and the
same budget used in the unindexed row inequality. -/
theorem indexed_hfin_of_row_bound
    (h : ∀ c : Fin 719 → ℂ, rowBudget lam c ≤ brow63 5 center c) :
    ∀ c : Fin 719 → ℂ, (∑ a : Fin 3001,
      ‖(∑ n ∈ lowFreq (fun i => sinSqSupport (center i)),
        lowCoeff (13 / 8) (fun i => sinSqSupport (center i))
          (fun i => sinSqWeight (center i)) c n * (rowEntry 5 n (rowIndex a) : ℂ)) -
        ∑ i, lam c i * atomRow (13 / 8) (fun i => sinSqSupport (center i))
          (fun i => sinSqWeight (center i)) i (rowIndex a)‖ ^ 2) +
      gramTail2 5 (13 / 8) (lowFreq fun i => sinSqSupport (center i))
        (lowCoeff (13 / 8) (fun i => sinSqSupport (center i))
          (fun i => sinSqWeight (center i)) c) 19 (7 / 5) 1500 ≤ brow63 5 center c := by
  exact (hfin_iff_indexed 5 center 19 (7 / 5) lam (brow63 5 center)).mp
    ((hfin_brow63_iff lam).mpr h)

end

end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.double_reindex
#print axioms AEGIS.Hfin1500Binding.Pform_eq

#print axioms AEGIS.Hfin1500Binding.lowCoeff_eq_uvec_mul_mode
#print axioms AEGIS.Hfin1500Binding.indexed_hfin_of_row_bound

#print axioms AEGIS.Hfin1500Binding.lowCoeff_error

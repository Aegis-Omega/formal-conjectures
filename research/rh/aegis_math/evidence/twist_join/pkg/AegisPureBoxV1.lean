/-
AEGIS Ω · Weighted Pure. The CRT columns and reciprocity are from
AEGIS-Pure-2712. The common index is chosen after summing the row energies.
-/
import AegisPureJointV1
import AegisClassSupplyV1
import AegisTwistDensityV1

set_option maxHeartbeats 1400000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic

open Finset Filter ClassSupply TwistBox GqAnalytic
open scoped Classical

variable {U N : ℕ} [NeZero N] {P D : Finset ℕ} {a : ZMod N}
    {ι : Type*} (J : Finset ι) (w : ι → ℕ → ℂ)

lemma half (hs : support P U) (hu : 5 ≤ U) :
    2 * budget P (U^4 / 4+1) U ≤ (U:ℝ)^4 := by
  have hp : P ⊆ Ioc 0 U := fun p h => mem_Ioc.mpr ⟨(hs p h).1.pos,(hs p h).2.2⟩
  have hc : P.card ≤ U := by simpa using card_le_card hp
  have h₁ : P.card * U^2 ≤ U^3 := by
    apply (Nat.mul_le_mul_right _ hc).trans_eq
    ring
  have h₂ : 5 * U^3 ≤ U^4 := (Nat.mul_le_mul_right (U^3) hu).trans_eq (by ring)
  have h₃ := Nat.pow_le_pow_left hu 3
  have h₄ : 2 * (U^4/4 + 1 + P.card * U^2) ≤ U^4 := by omega
  unfold budget
  exact_mod_cast h₄

/-- A quarter-grid is enough. Deleting up to half the primes need not
incur even a factor two in the original bound. -/
lemma robust (hs : support P U) (hu : 5 ≤ U) (S : Finset ℕ)
    (hD : D ⊆ S) (hS : ∀ d ∈ S, d.Prime ∧ d % 4 = 3 ∧ d ≤ U^4)
    (hc : 0 < S.card) (hr : S.card ≤ 2 * D.card) :
    ∃ d ∈ D, rows J P w d ≤ (U:ℝ)^4 / S.card * trace J P w := by
  have hp : (0:ℝ) < S.card := by exact_mod_cast hc
  have ht : (S.card:ℝ) ≤ 2 * D.card := by exact_mod_cast hr
  have h0 : D.Nonempty := card_pos.mp (by omega)
  have he := half hs hu
  have hb : budget P (U^4/4+1) U ≤ D.card * ((U:ℝ)^4 / S.card) := by
    rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm]
    have hpos : 0 ≤ budget P (U^4/4+1) U := by unfold budget; positivity
    calc
      _ ≤ (2 * D.card) * budget P (U^4/4+1) U := mul_le_mul_of_nonneg_right ht hpos
      _ = (D.card:ℝ) * (2 * budget P (U^4/4+1) U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  apply common_of_sum J w h0
  rw [← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (nonneg J w P))
  refine rows_sum J w (t:=fun d => d/4) hs (stride_four hs) ?_
  intro d hd
  obtain ⟨pr,h₃,hb'⟩ := hS d (hD hd)
  exact ⟨pr,h₃,by omega,by omega⟩

def safe (a : ZMod N) (η H : ℝ) (U : ℕ) :=
  progress a U (U^4) \ ((Ioc 0 (U^4)).filter (Bad N η H))

lemma reservoir (ha : IsUnit a) {η : ℝ} (hη : 0 < η) (H : ℝ) :
    ∀ᶠ U : ℕ in atTop, 0 < (progress a U (U^4)).card ∧
      (progress a U (U^4)).card < 2 * (safe a η H U).card := by
  obtain ⟨C,hC,h⟩ := bad_count N H (show 0 < η/4 by positivity) (by linarith : 2*(η/4) < η)
  filter_upwards [dominates ha (show 0 < η/4 by positivity) hC,
    eventually_gt_atTop (0:ℕ)] with U hv hu
  let F := (Ioc 0 (U^4)).filter (Bad N η H)
  have e : 2 * F.card < (progress a U (U^4)).card := by
    exact_mod_cast (mul_le_mul_of_nonneg_left (h (U^4) (by positivity))
      (show (0:ℝ) ≤ 2 by norm_num)).trans_lt hv
  have hc : (progress a U (U^4)).card ≤ (safe a η H U).card + F.card :=
    card_le_card_sdiff_add_card
  omega

/-- The threshold for U precedes the choice of the prime support,
the number of rows and all complex coefficients. No RH input. -/
theorem joint_box (ha : IsUnit a)
    (ha₈ : ∀ d : ℕ, (d:ZMod N) = a → d % 8 = 7 ∧ N.Coprime d)
    {β : ℝ} (hb : 1/2 < β) (H : ℝ) :
    ∀ᶠ U : ℕ in atTop, ∀ (ι : Type*) (J : Finset ι) (w : ι → ℕ → ℂ) (P : Finset ℕ), support P U →
    ∃ d : ℕ, ∃ _hd : Fact d.Prime, d ∈ progress a U (U^4) ∧
      rows J P w d ≤ (U:ℝ)^4 / (progress a U (U^4)).card * trace J P w ∧
      ∀ ξ : DirichletCharacter ℂ N, ∀ z : ℂ, β ≤ z.re → |z.im| ≤ H →
        entL (quadTwist ξ d) z ≠ 0 := by
  filter_upwards [reservoir ha (sub_pos.mpr hb) H,eventually_ge_atTop 5] with U hr hu
  intro _ I v Q hQ
  have hD : safe a (β-1/2) H U ⊆ progress a U (U^4) := sdiff_subset
  obtain ⟨d,hd,hw⟩ := robust I v hQ hu _ hD (by
    intro d ht
    obtain ⟨hi,hp,ha'⟩ := mem_filter.mp ht
    have h₈ := (ha₈ d ha').1
    exact ⟨hp,by omega,(mem_Ioc.mp hi).2⟩) hr.1 hr.2.le
  have hd' := hD hd
  obtain ⟨hi,pr,hr'⟩ := mem_filter.mp hd'
  have hd₀ : Fact d.Prime := ⟨pr⟩
  refine ⟨d,hd₀,hd',hw,?_⟩
  intro ξ z hz hH hz₀
  apply (mem_sdiff.mp hd).2
  have h := mem_Ioc.mp hi
  obtain ⟨h₈,hcop⟩ := ha₈ d hr'
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,h.2⟩,hd₀,h₈,hcop,ξ,z,by linarith,hH,hz₀⟩

#print axioms robust
#print axioms reservoir
#print axioms joint_box
end AegisOmega.KernelMean.Packet.Dyadic

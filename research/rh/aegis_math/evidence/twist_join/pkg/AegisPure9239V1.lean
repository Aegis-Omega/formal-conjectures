/-
AEGIS Ω · Weighted Pure. The CRT columns and reciprocity are from
AEGIS-Pure-2712. The common index is chosen after summing the row energies.
-/
import AegisPureBoxV1
import AegisMeshZLV1

set_option maxHeartbeats 1000000
noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset Filter GqAnalytic DiscreteZL.Lift

theorem correct_pool (U : ℕ) :
    ClassSupply.progress ((9239:ℕ):ZMod 18480) U (U^4) = classPool U := by
  ext d
  simp only [classPool, ClassSupply.progress, mem_filter, ZMod.natCast_eq_natCast_iff']

theorem lower :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ U : ℕ, 18480 ≤ U → K ≤ U →
      ((U^4:ℕ):ℝ) ≤ (classPool U).card * (K * Real.log (U^4:ℕ)) := by
  have h : IsUnit ((9239:ℕ):ZMod 18480) := (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
  simpa only [correct_pool] using ClassSupply.supply h

/-- The original weighted goal with a smaller numerator, the actual level 18480
and simultaneous exclusion for the whole half-strip, using the same prime. -/
theorem weighted_clean {β : ℝ} (hb : 1/2 < β) (H : ℝ) :
    ∀ᶠ U : ℕ in atTop, ∀ (ι : Type*) (J : Finset ι) (a : ι → ℕ → ℂ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≤ U) →
    ∃ d : ℕ, ∃ hd : Fact d.Prime, U < d ∧ d ≤ U^4 ∧ d % 18480 = 9239 ∧
      (∑ j ∈ J, ‖∑ p ∈ P, a j p * ((@legendreSym d hd p:ℤ):ℂ)‖^2) ≤
        (U:ℝ)^4 / (classPool U).card * ∑ j ∈ J, ∑ p ∈ P, ‖a j p‖^2 ∧
      ∀ ξ : DirichletCharacter ℂ 18480, ∀ z : ℂ, β ≤ z.re → |z.im| ≤ H →
        entL (quadTwist ξ d) z ≠ 0 := by
  have h : IsUnit ((9239:ℕ):ZMod 18480) := (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
  filter_upwards [joint_box h (fun d hd => residue_class (in_class hd)) hb H]
    with U hU
  intro ι J a P hP
  obtain ⟨d,hd,hm,hw,hz⟩ := hU ι J a P hP
  rw [correct_pool] at hm hw
  obtain ⟨hl,ht,pr,hr⟩ := mem_pool_iff.mp hm
  refine ⟨d,hd,hl,ht,hr,?_,hz⟩
  simpa only [rows,trace,symbol_at,Complex.ofReal_intCast] using hw

/-- A nonempty simultaneous test on all characters occurs before projecting
to the Q18 predicate. In particular we do not choose another d for the ray. -/
theorem mesh_and_ray (s : ℂ) {β : ℝ} (hb : 1/2 < β) (hs : β < s.re) :
    ∀ᶠ U : ℕ in atTop, ∀ (a : DirichletCharacter ℂ 18480 → ℕ → ℂ)
    (P : Finset ℕ), support P U →
    ∃ d : Nat.Primes, U < (d:ℕ) ∧ (d:ℕ) ≤ U^4 ∧
      ((d:ℕ) : ZMod 18480) = ((9239:ℕ) : ZMod 18480) ∧
      rows univ P a d ≤ (U:ℝ)^4 / (classPool U).card * trace univ P a ∧
      (∀ x : ℝ, β < x → ∀ ξ : DirichletCharacter ℂ 18480,
        entL (quadTwist ξ d) x ≠ 0) ∧
      ∀ ξ : DirichletCharacter ℂ 18480, entL (quadTwist ξ d) s ≠ 0 := by
  filter_upwards [weighted_clean hb |s.im|] with U ht
  intro a P hp
  obtain ⟨d,hd,hl,hu,hr,hb',hz⟩ := ht _ univ a P hp
  refine ⟨⟨d,hd.out⟩,hl,hu,?_,?_,?_,fun ξ => hz ξ s hs.le le_rfl⟩
  · change (d:ZMod 18480) = _
    rw [ZMod.natCast_eq_natCast_iff',hr]
  · change rows univ P a d ≤ _
    simpa only [rows,trace,symbol_at,Complex.ofReal_intCast] using hb'
  · exact fun x hx ξ => hz ξ x (by simpa using hx.le) (by simp)

theorem joint_selection : TwistSelection := by
  intro s β hb hs
  obtain ⟨U,hU⟩ := (mesh_and_ray s hb hs).exists
  let P := (Ioc 2 U).filter Nat.Prime
  have hp : support P U := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨h₂,(mem_Ioc.mp h₁).1.ne',(mem_Ioc.mp h₁).2⟩
  obtain ⟨d,_,_,hr,_,hx,hz⟩ := hU (fun ξ p => ξ p / (p:ℂ)) P hp
  exact ⟨d,hr,hx,hz⟩

#print axioms lower
#print axioms weighted_clean
#print axioms mesh_and_ray
#print axioms joint_selection
end AegisOmega.KernelMean.Packet.Dyadic

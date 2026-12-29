/-
AEGIS Ω · Weighted Pure. The CRT columns and reciprocity are from
AEGIS-Pure-2712. The common index is chosen after summing the row energies.
-/
import AegisPureWeightedV1

noncomputable section
namespace AegisOmega.KernelMean.Packet.Dyadic
open Finset

variable {b c p r M U : ℕ} {P : Finset ℕ}

/-- Any affine sampling of a complete CRT period is still a complete period
when the step is a unit. The offset can be chosen after the step. -/
lemma affine_zero (hp : p.Prime) (hr : r.Prime) (ho : p ≠ 2) (hne : p ≠ r)
    (hb : b.Coprime (p*r)) (c : ℕ) :
    ∑ n ∈ range (p*r), symbol p (b*n+c) * symbol r (b*n+c) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  let e := ZMod.chineseRemainder (Nat.coprime_primes hp hr |>.mpr hne)
  let f : ZMod (p*r) → ℝ := fun z => (quadraticChar (ZMod p) (e z).1:ℝ) *
    (quadraticChar (ZMod r) (e z).2:ℝ)
  have eq (n : ℕ) : f n = symbol p n * symbol r n := by
    rw [symbol_z, symbol_z]
    unfold f
    rw [map_natCast e]
    rfl
  let hu := (ZMod.isUnit_iff_coprime b (p*r)).mpr hb
  let u : Equiv.Perm (ZMod (p*r)) :=
    (Units.mulLeft hu.unit).trans (Equiv.addRight c)
  calc
    _ = ∑ n ∈ range (p*r), f (u n) := by
      refine sum_congr rfl fun n _ => ?_
      rw [← eq, Nat.cast_add, Nat.cast_mul]
      rfl
    _ = ∑ n : ZMod (p*r), f (u n) := range_eq_mod _ (fun z => f (u z))
    _ = ∑ n : ZMod (p*r), f n := Equiv.sum_comp u f
    _ = 0 := by
      rw [← range_eq_mod]
      simp_rw [eq]
      exact cross_zero hp hr ho hne

lemma affine_short (hp : p.Prime) (hr : r.Prime) (b c M : ℕ) :
    |∑ n ∈ range M, symbol p (b*n+c) * symbol r (b*n+c)| ≤ M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (s:=range M) (fun n _ => cross_bound hp hr (b*n+c))).trans (by simp)

lemma affine_off (hp : p.Prime) (hr : r.Prime) (ho : p ≠ 2) (hne : p ≠ r)
    (hb : b.Coprime (p*r)) (c M : ℕ) :
    |∑ n ∈ range M, symbol p (b*n+c) * symbol r (b*n+c)| ≤ (p:ℝ)*r := by
  have hpr := Nat.mul_pos hp.pos hr.pos
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  induction M using Nat.strong_induction_on with
  | h M ih =>
    rcases le_or_gt M (p*r) with hs|hs
    · exact (affine_short hp hr b c M).trans (by exact_mod_cast hs)
    have e := ih (M-p*r) (by omega)
    nth_rw 1 [← Nat.add_sub_of_le hs.le]
    rw [sum_range_add, affine_zero hp hr ho hne hb, zero_add]
    refine le_trans (le_of_eq (congrArg (fun x : ℝ => |x|) (sum_congr rfl ?_))) e
    intro n _
    simp [symbol_z,Nat.cast_add,Nat.cast_mul]

/-- Only nodes 3 modulo 4 are charged. -/
lemma stride_four (hP : support P U) :
    pairBound P M U (fun n => 4*n+3) := by
  intro p hp r hr
  obtain ⟨pp,po,pu⟩ := hP p hp
  obtain ⟨rp,ro,ru⟩ := hP r hr
  by_cases he : r = p
  · rw [if_pos he]
    exact (affine_short pp rp 4 3 M).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [if_neg he,zero_add,sq]
  have h : Nat.Coprime 4 (p*r) := by
    have h₂ := (pp.odd_of_ne_two po).mul (rp.odd_of_ne_two ro)
    exact h₂.coprime_two_left.pow_left 2
  exact (affine_off pp rp po (Ne.symm he) h 3 M).trans (by gcongr)

#print axioms affine_zero
#print axioms stride_four
end AegisOmega.KernelMean.Packet.Dyadic

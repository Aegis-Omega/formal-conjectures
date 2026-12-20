import New.Spanning.SecondMoment.FewTranslates

/-!
# Geometric steps with the affine floor retained

Uses IsSpread and the dimension identity from Levent Alpöge's proof,
readable edition by Anthropic, PBC, Apache-2.0, revision
72fead102f663d5c7a407964a13dc0cf9d977207,
src/New/Spanning/SecondMoment/FewTranslates.lean.
The centered recurrence below has rate dim V / (2 dim W) right up to
the translated floor. The final rounding accounts for one discrete step.
-/
noncomputable section
open Module LinearMap Finset Submodule Real
namespace New
variable {Θ V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
variable {B : Θ → V →ₗ[ℂ] W} {η : ℝ}

def gapAbove (η : ℝ) (F : Submodule ℂ W) : ℝ :=
  finrank ℂ W - finrank ℂ F - 2 * η * finrank ℂ W

lemma IsSpread.cut_gap (h : IsSpread B η) (hW : 0 < finrank ℂ W) (F : Submodule ℂ W) :
    ∃ s : Θ, gapAbove η (F ⊔ range (B s)) ≤
      (1 - finrank ℂ V / (2 * finrank ℂ W)) * gapAbove η F := by
  obtain ⟨s,hs⟩ := h F
  refine ⟨s,?_⟩
  have hd : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  have hsum : (finrank ℂ ↥(F ⊔ range (B s)) : ℝ) + finrank ℂ (F.comap (B s)) =
      finrank ℂ F + finrank ℂ V := by exact_mod_cast finrank_sup_range_add_finrank_comap (B s) F
  have algebra : (1 - finrank ℂ V / (2 * finrank ℂ W)) * gapAbove η F =
      gapAbove η F - finrank ℂ V +
        ((1 + finrank ℂ F / finrank ℂ W) / 2 + η) * finrank ℂ V := by
    unfold gapAbove
    field_simp
    ring
  rw [algebra]
  unfold gapAbove
  linarith only [hs,hsum]

lemma IsSpread.iterate_gap (h : IsSpread B η) (hW : 0 < finrank ℂ W)
    (hη : 0 ≤ η) (l : ℕ) :
    ∃ t : Finset Θ, #t ≤ l ∧
      gapAbove η (⨆ s ∈ t, range (B s)) ≤
        exp (-(l * (finrank ℂ V / (2 * finrank ℂ W)))) * finrank ℂ W := by
  classical
  set r : ℝ := finrank ℂ V / (2 * finrank ℂ W)
  induction l with
  | zero =>
    refine ⟨∅,le_rfl,?_⟩
    simp only [gapAbove,Nat.cast_zero,zero_mul,neg_zero,exp_zero,one_mul]
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  | succ l ih =>
    obtain ⟨t,ht,he⟩ := ih
    let F : Submodule ℂ W := ⨆ s ∈ t, range (B s)
    by_cases hd : gapAbove η F ≤ 0
    · exact ⟨t,ht.trans l.le_succ,hd.trans (by positivity)⟩
    have hp : 0 < gapAbove η F := not_le.mp hd
    obtain ⟨s,hs⟩ := h.cut_gap hW F
    refine ⟨insert s t,(card_insert_le s t).trans (by omega),?_⟩
    rw [Finset.iSup_insert,sup_comm]
    calc
      gapAbove η (F ⊔ range (B s)) ≤ (1-r) * gapAbove η F := hs
      _ ≤ exp (-r) * (exp (-(l * r)) * finrank ℂ W) :=
        (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg r) hp.le).trans
          (mul_le_mul_of_nonneg_left he (exp_pos _).le)
      _ = exp (-((l + 1 : ℕ) * r)) * finrank ℂ W := by
        rw [← mul_assoc,← exp_add]
        push_cast
        ring_nf

lemma IsSpread.rate_cap (h : IsSpread B η) (hW : 0 < finrank ℂ W) (hη : η ≤ 1/32) :
    (finrank ℂ V : ℝ) / (2 * finrank ℂ W) ≤ 11/10 := by
  let F : Submodule ℂ W := ⊥
  obtain ⟨s,hs⟩ := h F
  have hd : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  apply (div_le_iff₀ (by positivity)).2
  have hsum : (finrank ℂ ↥(F ⊔ range (B s)) : ℝ) + finrank ℂ (F.comap (B s)) =
      finrank ℂ F + finrank ℂ V := by exact_mod_cast finrank_sup_range_add_finrank_comap (B s) F
  have hsub : (finrank ℂ ↥(F ⊔ range (B s)) : ℝ) ≤ finrank ℂ W :=
    by exact_mod_cast Submodule.finrank_le _
  have hzero : (finrank ℂ F : ℝ) = 0 := by simp [F]
  simp only [hzero,zero_div,add_zero] at hs
  linarith only [hsub,hs,hsum,hzero,hd,
    mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) (finrank ℂ V))]

lemma IsSpread.affine_cover [Nontrivial V] (h : IsSpread B η)
    (hW : 0 < finrank ℂ W) (hη : 0 ≤ η) (hsmall : η ≤ 1/32) {L : ℝ} (hL : 0 ≤ L) :
    ∃ t : Finset Θ, #t * (finrank ℂ V : ℝ) ≤ 4 * L * finrank ℂ W ∧
      ((1 - 2 * η - 10/3 / (exp L)^2) * finrank ℂ W) ≤
      finrank ℂ ↥(⨆ s ∈ t, range (B s)) := by
  have hd : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  have hv : (0 : ℝ) < finrank ℂ V := by exact_mod_cast finrank_pos
  set r : ℝ := finrank ℂ V / (2 * finrank ℂ W) with hr
  have hrp : 0 < r := by positivity
  have hcap : r ≤ 11/10 := h.rate_cap hW hsmall
  let l := ⌊2*L/r⌋₊
  obtain ⟨t,ht,hg⟩ := h.iterate_gap hW hη l
  have hfloor : (l : ℝ)*r ≤ 2*L := (le_div_iff₀ hrp).mp (Nat.floor_le (by positivity))
  have hl : 2*L < ((l : ℝ)+1)*r := (div_lt_iff₀ hrp).mp (Nat.lt_floor_add_one _)
  have hexp : exp (11/10) ≤ 10/3 := by
    have h₁ : exp (1/10) ≤ 10/9 := by
      have h₂ := one_sub_le_exp_neg (1/10)
      rw [exp_neg] at h₂
      have h₃ := (le_inv_comm₀ (by norm_num : (0:ℝ) < 1-1/10) (exp_pos _)).mp h₂
      norm_num at h₃ ⊢
      exact h₃
    rw [show (11:ℝ)/10 = 1+1/10 by norm_num,exp_add]
    nlinarith only [mul_le_mul exp_one_lt_three.le h₁ (exp_pos _).le (by norm_num)]
  refine ⟨t,?_,?_⟩
  · have htl : (#t : ℝ) ≤ l := by exact_mod_cast ht
    have hle : (#t:ℝ)*r ≤ 2*L := (mul_le_mul_of_nonneg_right htl hrp.le).trans hfloor
    rw [hr,← mul_div_assoc] at hle
    linarith only [(div_le_iff₀ (by positivity)).mp hle]
  · have he : exp (-(l*r)) ≤ 10/3 / (exp L)^2 := by
      calc
        _ ≤ exp (11/10 - 2*L) := exp_le_exp.mpr (by linarith only [hl,hcap])
        _ = exp (11/10) / (exp L)^2 := by rw [exp_sub,two_mul,exp_add,sq]
        _ ≤ _ := div_le_div_of_nonneg_right hexp (by positivity)
    have hfin := hg.trans (mul_le_mul_of_nonneg_right he hd.le)
    unfold gapAbove at hfin
    linarith only [hfin]

#print axioms IsSpread.cut_gap
#print axioms IsSpread.affine_cover
end New
end

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisWeightedSpreadV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# A cover at the weighted rate

Adapts the finite-set iteration and floor estimate from AEGIS AegisSpreadV1.
The original subspace dimension identity is from Levent Alpöge's proof,
readable edition by Anthropic, PBC, 72fead102f663d5c7a407964a13dc0cf9d977207,
New/Spanning/SecondMoment/FewTranslates.lean, Apache-2.0.
-/

noncomputable section
open Module LinearMap Finset Submodule Real New
namespace AegisOmega.Weighted
variable {Θ V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  {B : Θ → V →ₗ[ℂ] W} {q η a : ℝ}

def gap (η : ℝ) (F : Submodule ℂ W) : ℝ :=
  finrank ℂ W - finrank ℂ F - 2 * η * finrank ℂ W

theorem Spreads.step (h : Spreads B q η) (hW : 0 < finrank ℂ W)
    (hη : 0 ≤ η) (ha : 1/2 ≤ a) (haq : a + η ≤ q) (F : Submodule ℂ W) :
    ∃ s : Θ, gap η (F ⊔ range (B s)) ≤
      (1 - a * finrank ℂ V / finrank ℂ W) * gap η F := by
  obtain ⟨s,hs⟩ := h F
  refine ⟨s,?_⟩
  have hd : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  have hsum : (finrank ℂ ↥(F ⊔ range (B s)) : ℝ) + finrank ℂ (F.comap (B s)) =
      finrank ℂ F + finrank ℂ V := by exact_mod_cast finrank_sup_range_add_finrank_comap (B s) F
  have hα : 0 ≤ 1 - (finrank ℂ F : ℝ) / finrank ℂ W :=
    sub_nonneg.mpr ((div_le_one hd).mpr (by exact_mod_cast F.finrank_le))
  have hcoef : 1 - q * (1 - (finrank ℂ F : ℝ) / finrank ℂ W) + η ≤
      1 - a * (1 - (finrank ℂ F : ℝ) / finrank ℂ W - 2 * η) := by
    linarith only [mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right hη) haq) hα,
      mul_le_mul_of_nonneg_right ha hη]
  have hid : (1 - a * finrank ℂ V / finrank ℂ W) * gap η F =
      gap η F - finrank ℂ V +
        (1 - a * (1 - finrank ℂ F / finrank ℂ W - 2 * η)) * finrank ℂ V := by
    unfold gap
    field_simp
    ring
  rw [hid]
  unfold gap
  linarith only [hsum,hs.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _))]

theorem Spreads.cap (h : Spreads B q η) (hW : 0 < finrank ℂ W)
    (haq : a + η ≤ q) : a * finrank ℂ V / finrank ℂ W ≤ 1 := by
  have hd : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  obtain ⟨s, hs⟩ := h ⊥
  have hsum : (finrank ℂ ↥((⊥ : Submodule ℂ W) ⊔ range (B s)) : ℝ) +
      finrank ℂ ((⊥ : Submodule ℂ W).comap (B s)) = finrank ℂ (⊥ : Submodule ℂ W) + finrank ℂ V :=
    by exact_mod_cast finrank_sup_range_add_finrank_comap (B s) ⊥
  have hsub : (finrank ℂ ↥((⊥ : Submodule ℂ W) ⊔ range (B s)) : ℝ) ≤ finrank ℂ W :=
    by exact_mod_cast Submodule.finrank_le _
  have hz : (finrank ℂ (⊥ : Submodule ℂ W) : ℝ) = 0 := by simp
  simp only [hz, zero_div, sub_zero] at hs
  apply (div_le_one hd).mpr
  linarith only [hs, hsum, hsub, hz, mul_le_mul_of_nonneg_right haq (Nat.cast_nonneg (finrank ℂ V))]

theorem Spreads.iterate (h : Spreads B q η) (hW : 0 < finrank ℂ W)
    (hη : 0 ≤ η) (ha : 1/2 ≤ a) (haq : a + η ≤ q) (l : ℕ) :
    ∃ t : Finset Θ, #t ≤ l ∧
      gap η (⨆ s ∈ t, range (B s)) ≤
        exp (-(l * (a * finrank ℂ V / finrank ℂ W))) * finrank ℂ W := by
  classical
  set r : ℝ := a * finrank ℂ V / finrank ℂ W
  induction l with
  | zero =>
    refine ⟨∅,le_rfl,?_⟩
    simp only [gap,Nat.cast_zero,zero_mul,neg_zero,exp_zero,one_mul]
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
  | succ l ih =>
    obtain ⟨t,ht,he⟩ := ih
    let F : Submodule ℂ W := ⨆ s ∈ t, range (B s)
    by_cases hd : gap η F ≤ 0
    · exact ⟨t,ht.trans l.le_succ,hd.trans (by positivity)⟩
    have hp : 0 < gap η F := not_le.mp hd
    obtain ⟨s,hs⟩ := h.step hW hη ha haq F
    refine ⟨insert s t,(card_insert_le s t).trans (by omega),?_⟩
    rw [Finset.iSup_insert,sup_comm]
    calc
      gap η (F ⊔ range (B s)) ≤ (1-r) * gap η F := hs
      _ ≤ exp (-r) * (exp (-(l * r)) * finrank ℂ W) :=
        (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg r) hp.le).trans
          (mul_le_mul_of_nonneg_left he (exp_pos _).le)
      _ = exp (-((l + 1 : ℕ) * r)) * finrank ℂ W := by
        rw [← mul_assoc,← exp_add]
        push_cast
        ring_nf

/-- Budget C is on the full source, before restriction to ramified vectors. -/
theorem Spreads.cover [Nontrivial V] (h : Spreads B q η) (hW : 0 < finrank ℂ W)
    (hη : 0 ≤ η) (ha : 1/2 ≤ a) (haq : a + η ≤ q)
    {C : ℝ} (hC : 0 ≤ C) (hprice : C * (1 - a) ≤ 1/10) :
    ∃ t : Finset Θ, #t * (finrank ℂ V : ℝ) ≤ C * finrank ℂ W ∧
      (1 - 2 * η - 10/3 / exp C) * finrank ℂ W ≤
        finrank ℂ ↥(⨆ s ∈ t, range (B s)) := by
  have hd : (0 : ℝ) < finrank ℂ W := by exact_mod_cast hW
  have hv : (0 : ℝ) < finrank ℂ V := by exact_mod_cast finrank_pos
  have hap : 0 < a := by linarith
  set r : ℝ := a * finrank ℂ V / finrank ℂ W with hr
  have hrp : 0 < r := by positivity
  have hcap : r ≤ 1 := h.cap hW haq
  let l := ⌊C*a/r⌋₊
  obtain ⟨t,ht,hg⟩ := h.iterate hW hη ha haq l
  have hfloor : (l : ℝ)*r ≤ C*a := (le_div_iff₀ hrp).mp (Nat.floor_le (by positivity))
  have hl : C*a < ((l : ℝ)+1)*r := (div_lt_iff₀ hrp).mp (Nat.lt_floor_add_one _)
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
    have hle : (#t:ℝ)*r ≤ C*a := (mul_le_mul_of_nonneg_right htl hrp.le).trans hfloor
    rw [hr, ← mul_div_assoc] at hle
    apply le_of_mul_le_mul_left _ hap
    linarith only [(div_le_iff₀ hd).mp hle]
  · have he : exp (-(l*r)) ≤ 10/3 / exp C := by
      calc
        _ ≤ exp (11/10 - C) := exp_le_exp.mpr (by linarith only [hl, hcap, hprice])
        _ = exp (11/10) / exp C := exp_sub _ _
        _ ≤ _ := div_le_div_of_nonneg_right hexp (by positivity)
    have hfin := hg.trans (mul_le_mul_of_nonneg_right he hd.le)
    unfold gap at hfin
    linarith only [hfin]

end AegisOmega.Weighted

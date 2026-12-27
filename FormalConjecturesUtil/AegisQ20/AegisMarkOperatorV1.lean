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

/- Q20. Uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
Modified by AEGIS on 2026-12-27. See the local attribution notices below. -/
module

public import FormalConjecturesUtil.AegisQ20.New.OneLift.ComparisonOperator.FirstFactors
public import FormalConjecturesUtil.AegisQ20.New.OneLift.ComparisonOperator.GluingMaps
public import FormalConjecturesUtil.AegisQ20.New.OneLift.LiftVolumeHeight

@[expose] public section

/-! # Rescale all twists together, with integral images and a uniform operator bound. -/

/- AEGIS Ω, 27 December 2026. Cutoff-free first-factor estimate, after New/OneLift/ComparisonOperator/FirstFactors.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. A common normalization for all twists, after New/OneLift/ComparisonOperator/GluingMaps.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Tight frame argument adapted from New/OneLift/LiftVolumeHeight.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Compression with the smaller size, preserving the Hecke ratio. After New/OneLift/LiftVolumeHeight.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

section
noncomputable section

namespace New.Data

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : Data P} {ϑ : D.TameChar}

lemma firstFactorSize_band {q n : ℕ} {H : ℤ}
    (hq : q = Fintype.card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap))
    (hn : n ≤ (10 * D.m + 1) * q) (hn_le_M : n ≤ D.M) (H_pos : 0 < H)
    (H_le : H ≤ (n ^ n) ^ 3) (φ : ℂ ≃+* ℂ) :
    ‖φ (D.chosenGroupOrder ^ 2)‖ ^ 2 *
        (Nat.card (StdClasses (stdLevel D.E D.CarrierIndex)) *
          (Nat.card (StdClasses (stdLevel D.E (Fin D.m))) *
            (rexp D.x₁ * rexp D.x₁ *
              (rexp D.x₁ * Fintype.card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) *
                √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q)))))) ^ 2 ≤
      rexp (D.f * D.m * D.b * (D.logB * (Real.exp 1000))) := by
  -- With M = `D.M` and R the residue ring of `D.untwistedModulus 2`: both class numbers are at
  -- most exp(x³⁰), H ≤ n³ⁿ ≤ M³ⁿ, |GL(R)| ≤ |R|^{(3m)²}, and |R| ≤ (M²)^{2e} with
  -- e = `Core.numInfPlaces D.E`. The logarithm of the product is then the left side of `h_scale`,
  -- and with n ≤ (10 m + 1) q the scale inequalities of the data put it below f m b (log b)exp(1000).
  have h_scale :
      4 * log D.chosenGroupOrder +
        2 * (D.x ^ 30 + (D.x ^ 30 + (D.x₁ + D.x₁ +
          (D.x₁ + 2 * (2 * Core.numInfPlaces D.E * (2 * D.m + D.m) ^ 2) * log D.M +
            (n * 3 * 2 * log D.M / 2 + 9 * ((12 * D.m + 1) * q) * log D.M / 2))))) ≤
      D.f * D.m * D.b * (D.logB * (Real.exp 1000)) := by
    grw [hn, hq]
    -- The term coming from q and the right hand side have the *same* f.
    -- Independently bounding them loses (log b)^(1/5).
    have hf : (0 : ℝ) < D.f := by positivity
    have hf0 : 0 ≤ log (D.f : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_iff_ne_zero.mpr (by exact_mod_cast hf.ne'))
    let logf (u : Bool) : D.HasLogBound u D.f (log (D.f : ℝ)) := by
      constructor
      cases u <;> simp [Real.exp_log hf, abs_of_pos hf]
    exact D.le_of_hasLogBound (by
      clear_aux_decl
      clear * - D hf0
      grind (splits := 99) [D.scale_inequalities])
  have h_carrier : card D.CarrierIndex ≤ D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_fin : card (Fin D.m) ≤ D.n D.m := by simpa using D.nat_le_of_hasLogBound
  grw [D.card_stdClasses_le_exp principalLevel_le_stdLevel h_carrier,
    D.card_stdClasses_le_exp principalLevel_le_stdLevel h_fin]
  grw [H_le, hn_le_M, card_eq_nat_card, card_GL_le,
    Modulus.card_residueRing_le (levelModulus_ideal_le normQ_mul_M_pow_mem_modulus),
    ← le_exp_of_log_le]
  -- The goals left are the inequality of logarithms, which is `h_scale`, and positivity conditions.
  all_goals simp [log_mul, ne, log_sqrt, pos, sqrt_eq_zero', ← pow_mul,
    toAutChar_one_and_toTwist_one_and_Q_one]
  exact h_scale

lemma weylNormSq_stdClassSum_stdClassSum_band {j : D.LiftIndex} {q n : ℕ} {H : ℤ}
    (hq : q = Fintype.card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap))
    (hn : n ≤ (10 * D.m + 1) * q) (hn_le_M : n ≤ D.M) (H_pos : 0 < H)
    (H_le : H ≤ (n ^ n) ^ 3) (φ : ℂ ≃+* ℂ)
    {F : Gf D.E D.CarrierIndex → Gf D.E (Fin D.m) →
      WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ}
    (hF : ∀ (w : Gf D.E D.CarrierIndex) (v : Gf D.E (Fin D.m)),
      √(weylNormSq (φ ∘ F w v)) ≤ rexp D.x₁ * rexp D.x₁ *
        (rexp D.x₁ * card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) *
          √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q)))) :
    weylNormSq (φ ∘ ((D.chosenGroupOrder ^ 2 : ℂ) •
        stdClassSum (stdLevel D.E D.CarrierIndex) fun w : Gf D.E D.CarrierIndex ↦
          stdClassSum (stdLevel D.E (Fin D.m)) (F w))) ≤
      rexp (D.f * D.m * D.b * (D.logB * (Real.exp 1000))) := by
  -- Each class sum multiplies the bound by its class number; the rest is numerical.
  have h_sum : √(weylNormSq (φ ∘ stdClassSum (stdLevel D.E D.CarrierIndex)
        fun w : Gf D.E D.CarrierIndex ↦ stdClassSum (stdLevel D.E (Fin D.m)) (F w))) ≤
      Nat.card (StdClasses (stdLevel D.E D.CarrierIndex)) *
        (Nat.card (StdClasses (stdLevel D.E (Fin D.m))) *
        (rexp D.x₁ * rexp D.x₁ *
          (rexp D.x₁ * card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) *
            √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q))))) :=
    sqrt_weylNormSq_classSum_le φ fun w ↦ sqrt_weylNormSq_classSum_le φ (hF w)
  grw (transparency := default) [weylNormSq_comp_smul, (sqrt_le_iff.1 h_sum).2]
  exact firstFactorSize_band hq hn hn_le_M H_pos H_le φ

/-- The vector `y` of weight `(untwistedDescentPair j).colsPlus` is integral at `h` away from the
norm `ϑ.normQ` of Q (the product of the norms of the places in `ϑ.Q`), and has small conjugates if
`ϑ.Q` is empty: the bound is exp(f m b (log b) exp(1000)), for the number f = `D.f` of infinite places, the
weight b = `D.b` and log b = `D.logB`. -/
structure BandSmall (ϑ : D.TameChar) (j : D.LiftIndex) (h : Gf D.E (FirstFactorIndex j))
    (y : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) : Prop where
  /-- `y` is `p`-integral at `h` for every prime `p` that does not divide `ϑ.normQ`. -/
  weylGauge_le_one (p : ℕ) [Fact p.Prime] [PadicPlace p] (hp : p.Coprime ϑ.normQ) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h y ≤ 1
  /-- If `ϑ.Q` is empty, all conjugates of `y` have squared norm at most exp(f m b (log b) exp(1000)). -/
  weylNormSq_le (hQ : ϑ.Q = ∅) (φ : ℂ ≃+* ℂ) :
    weylNormSq (φ ∘ y) ≤ Real.exp (D.f * D.m * D.b * (D.logB * (Real.exp 1000)))

lemma exists_band_leftSideSeries (j : D.LiftIndex) :
    ∃ c ≠ (0 : ℂ), ∀ (i : ChoiceIndex j) (ϑ : D.TameChar) (h : Gf D.E (FirstFactorIndex j)),
      BandSmall ϑ j h (star (c • leftSideSeries ϑ j i h)) := by
  -- Write the vector y as a double class sum of terms conj(k₀ · conj k₁ · k₂), three kernels of
  -- definite pairs, each made integral by a constant from `exists_ne_zero_isModKernelScale`;
  -- the last is evaluated on H·`stackedDetProdCoords`. Integrality: move the classes into the
  -- p-integral points and multiply the three bounds. Size: bound each term by duality, count the
  -- classes, via `weylNormSq_stdClassSum_stdClassSum_band`. `q` bounds the total number of
  -- determinants, over the infinite places.
  let q : ℕ := card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap)
  have h_detCount : ∑ τ : D.Φ, card (DetIndex j τ) ≤ q :=
    sum_le_card_nsmul _ _ _ fun τ _ ↦ card_detIndex_le j τ
  -- The degree n ≤ (10 m + 1) q and the denominator 0 < H ≤ n³ⁿ of ζ: by `h_denom`, each
  -- `H • stackedDetProdCoords j i Y l` is homogeneous of degree n, with coefficients in every
  -- subring of ℂ that contains the conjugates of the entries of `Y`.
  obtain ⟨n, hn, H, H_pos, H_le, h_denom⟩ :=
    exists_isHomogeneousOverEntries_smul_stackedDetProdCoords j
  grw [h_detCount] at hn
  have hn_le_M : n ≤ D.M := hn.trans D.nat_le_of_hasLogBound
  -- The constants of the three kernels: by `K₀`, `K₁`, `K₂`, cᵢ times the kernel is integral at
  -- p-integral points and has bounded conjugates.
  obtain ⟨c₀, hc₀, K₀⟩ := exists_ne_zero_isModKernelScale (Fin D.m) D.CarrierIndex D 0
  obtain ⟨c₁, hc₁, K₁⟩ := exists_ne_zero_isModKernelScale (Fin j) (FirstFactorIndex j) D 0
  obtain ⟨c₂, hc₂, K₂⟩ := exists_ne_zero_isModKernelScale (AddedIndex j) (FirstFactorIndex j) D
    n
  obtain ⟨c, hc, h_expand⟩ := exists_star_leftSideSeries_eq_classSum j
  let scale : ℂ := D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ * c
  refine ⟨scale, ?_, ?_⟩
  · simp [scale, H_pos.ne', ne, ← norm_pos_iff, hc, hc₀, hc₁, hc₂]
  intro ⟨u, i⟩ ϑ h
  -- The characters and the data of the kernels; the data are integral away from `ϑ.normQ`.
  let 𝔪 : Modulus D.E := D.twistModulus ϑ 2
  let b' : AutChar D.E := (firstFactorChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Nat.card
    (FirstFactorIndex j)
  have hb : (firstFactorChar ϑ j).HasWeight (firstFactorCharExp j + -D.liftWeight j ·)
    (D.liftTamePart ϑ j) :=
    inferInstance
  have hb' : b'.HasWeight _ (D.liftTamePart ϑ j)⁻¹ := hb.inv.mul_upsilonU1_pow _
  let Ψ : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing → ℂ := fun x ↦
    (conj ∘ Pi.single (inclMatrix 𝔪.ResidueRing (inl ∘ inr ∘ inl)) 1) (𝔪.normNegOne • x)
  have hΨ (x : Matrix (FirstFactorIndex j) (Fin j) 𝔪.ResidueRing) :
    Ψ x ∈ Seesaw.integralAway ϑ.normQ := by
    simp [Ψ, apply_ite, Pi.single_apply]
  have h𝔪 : ↑(ϑ.normQ * D.M ^ 2) ∈ 𝔪.ideal := normQ_mul_M_pow_mem_modulus
  -- The kernels: `k₀`, `k₁` with their constants, and `θ w` as a linear map on polynomials.
  let k₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ℂ :=
    c₀ * modKernelStdSpace (stdSpace D.E (Fin D.m)) (twistedChiMPow ϑ j) 1 (unitModulus D.E) 1 1
      (1, v)
      w
  let k₁ : ℂ := c₁ * modKernelStdSpace (stdSpace D.E (Fin j)) 1 b' 𝔪 Ψ 1 (1, 1) h
  let θ (w : Gf D.E D.CarrierIndex) : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ →ₗ[ℂ]
    ℂ :=
    modKernelBilin (stdSpace D.E (AddedIndex j)) (stdSpace D.E (FirstFactorIndex j))
      (firstFactorChar ϑ j)
      (firstFactorChar ϑ j) 𝔪 (1, U.blockSumOne (1, U.blockSumOne (i.classRep, w))) (1, h)
      (addedDatum ϑ j u)
  have hy : star (scale • leftSideSeries ϑ j (u, i) h) =
      (D.chosenGroupOrder ^ 2 : ℂ) •
        stdClassSum (stdLevel D.E D.CarrierIndex) fun w ↦
          stdClassSum (stdLevel D.E (Fin D.m)) fun v ↦
          star ((k₀ v w * conj k₁) • c₂ • θ w ∘ (H • stackedDetProdCoords j i (D.shortRows i))) :=
    h_expand c₀ c₁ c₂ H u i ϑ h
  rw [hy]
  refine ⟨fun p _ _ hp ↦ ?_, fun hQ_empty φ ↦ ?_⟩
  · -- Integrality of each term of the double class sum.
    refine weylGauge_stdClassSum_stdClassSum_le_one h fun w v ↦ ?_
    -- The vector is a complex conjugate, so its factors are read at the place ι = `ιₚ ∘ conj`.
    let ι : ℂ →+* ℂ_[p] := ιₚ.comp conj
    have int₀ : ‖ι (k₀ v w)‖ ≤ 1 :=
      let _ : PadicPlace p := ⟨ι⟩
      norm_mul_modKernelStdSpace_twistedChiMPow_le_one K₀ v w
    have int₁ : ‖ιₚ k₁‖ ≤ 1 := norm_mul_modKernelStdSpace_one_le_one K₁ hb' h𝔪 hΨ hp h
    have gauge₂ : weylGauge (untwistedDescentPair j).colsPlus 0 h
        (star (c₂ • θ w ∘ (H • stackedDetProdCoords j i (D.shortRows i)))) ≤ 1 := by
      refine weylGauge_modKernelBilin_stackedDetProdCoords_le_one j i _ c₂ H
        (fun g' hg' h' hh' Y hY l ↦ ?_) w h
      let _ : PadicPlace p := ⟨ι⟩
      exact K₂.norm_le_one hb hb h𝔪 (addedDatum_mem_integralAway j u · ϑ.normQ)
        (isHomogeneous_iff_aeval_smul_X.2 (h_denom i Y l).aeval_smul_X) hp hg' hh'
        ((h_denom i Y l).mem_range _ hY)
    rw [star_smul, weylGauge_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans gauge₂
    simpa [ι] using (mul_le_of_le_one_left (norm_nonneg _) int₀).trans int₁
  · -- Size. With σ = φ ∘ conj, bound the σ-conjugates of the three kernels.
    let σ : ℂ ≃+* ℂ := starRingAut.trans φ
    have h_level : ϑ.normQ = 1 := by simp [hQ_empty]
    rw [h_level, one_mul] at h𝔪
    obtain ⟨hm, h_carrier, hj, h_first, h_added⟩ := card_le_gap j
    have size₀ (v : Gf D.E (Fin D.m)) (w : Gf D.E D.CarrierIndex) : ‖σ (k₀ v w)‖ ≤ rexp D.x₁ := by
      simpa [k₀] using K₀.norm_map_le hm h_carrier (Nat.zero_le _) (twistedChiMPow_hasWeight ϑ j)
        .one
        (𝔪 := unitModulus D.E) (Ψ := 1) (A := 1) (B := 1) Submodule.mem_top (by simp)
        (isHomogeneous_one _ _) σ (by simp) v w
    have size₁ : ‖σ (conj k₁)‖ ≤ rexp D.x₁ := by
      simpa [k₁] using K₁.norm_map_le hj h_first (Nat.zero_le _) .one hb' h𝔪 (Ψ := Ψ) (A := 1)
        (B := 1) (by simp [Ψ, apply_ite, ite_apply, Pi.single_apply]) (isHomogeneous_one _ _)
        (starRingAut.trans σ) (by simp) 1 h
    -- N bounds the datum `addedDatum`, and B the vector H·`stackedDetProdCoords` at small points.
    let N : ℕ := card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing)
    let B : ℝ := √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q))
    -- By duality it is enough to bound the kernel at every Q that is small at the small points.
    refine weylNormSq_stdClassSum_stdClassSum_band rfl hn hn_le_M H_pos H_le φ fun w v ↦
      sqrt_weylNormSq_comp_le_of_eval_le σ ((k₀ v w * conj k₁) • c₂ • θ w)
        (S := {z | ∀ x, ‖σ (z x)‖ ≤ D.M ^ 4})
        (fun l ↦ isHomogeneous_iff_aeval_smul_X.2 (h_denom i (D.shortRows i) l).aeval_smul_X)
        (fun z hz ↦ sqrt_weylNormSq_smul_eval_stackedDetProdCoords_le j i h_detCount H σ hz)
        fun Q hQ_hom hQ_le ↦ ?_
    have size₂ : ‖σ (c₂ * θ w Q)‖ ≤ rexp D.x₁ * N * B :=
      K₂.norm_map_le h_added h_first hn_le_M hb hb h𝔪 (norm_map_addedDatum_le j u) hQ_hom σ hQ_le
        _ h
    simpa [mul_assoc] using norm_mul_le_of_le (norm_mul_le_of_le (size₀ v w) size₁) size₂

end New.Data
end
end

section
noncomputable section
namespace New.Rows
open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory
open LinearMap Fintype LevelPlaces DescentPair
variable {P : Parameters} {D : Data P} (j : D.LiftIndex) (ϑ : D.Twist)

def bandFirstScale : ℂ := (exists_band_leftSideSeries j).choose

lemma bandFirstScale_ne_zero : bandFirstScale j ≠ 0 :=
  (exists_band_leftSideSeries j).choose_spec.1

/-- The first factor `φ″_{ϑ,i}`, the complex conjugate of `c″ Υ_{ϑ,i}`, where `Υ_{ϑ,i}`
(`leftSideSeries`) is a function on the finite points of `U(V″)` and `c″ = bandFirstScale j`. -/
def bandFirst (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
    WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ :=
  star (bandFirstScale j • leftSideSeries ϑ j i h)

lemma isIntegralAndSmall_bandFirst (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
    BandSmall ϑ j h (bandFirst j ϑ i h) :=
  (exists_band_leftSideSeries j).choose_spec.2 i ϑ h

/-- Arithmetic of the first factors: the value of `φ″_{ϑ,i}` at `h` is integral (`weylGauge` at
most `1`) at a place above a prime `l` that does not divide the norm of the level of `ϑ`. -/
lemma weylGauge_bandFirst_le_one (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) (l : ℕ)
    [Fact l.Prime] [PadicPlace l] (hl : l.Coprime ϑ.1.normQ) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h (bandFirst j ϑ i h) ≤ 1 :=
  (isIntegralAndSmall_bandFirst j ϑ i h).weylGauge_le_one l hl

/-- Arithmetic of the first factors: for the trivial twist, every conjugate
`σ ∘ bandFirst j 1 i h` of the values of `φ″_{1,i}` has squared norm (`weylNormSq`) at most
`exp (D.f * D.m * D.b * (D.logB * (Real.exp 1000)))`. -/
lemma weylNormSq_bandFirst_le (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j))
    (σ : ℂ ≃+* ℂ) :
    weylNormSq (σ ∘ bandFirst j 1 i h) ≤ exp (D.f * D.m * D.b * (D.logB * (Real.exp 1000))) :=
  (isIntegralAndSmall_bandFirst j 1 i h).weylNormSq_le rfl σ

set_option backward.isDefEq.respectTransparency false in
@[simps -isSimp] def bandGlue : FormTuples j →ₗ[ℂ] (D.descentPair ϑ j).FormV where
  toFun ζ := (D.M ^ (splittingV j ϑ).denominatorExponent : ℂ) • ∑ b :
    ChoiceIndex j × D.SecondFactorClasses,
    stdClassSum (gluingLevel j ϑ b.1.1) fun h : Gf D.E (FirstFactorIndex j) ↦
      (splittingV j ϑ).productForm (glueLattice j ϑ b.1) (h, b.2.out) (bandFirst j ϑ b.1 h) (ζ b)
  map_add' := by
    simp [↓classAut_gluingLevel_eq_bot, classSum, ↓finsum_eq_sum_of_fintype, sum_add_distrib]
  map_smul' a := by
    simp [↓classAut_gluingLevel_eq_bot, smul_comm a, ← smul_sum, classSum,
      ↓finsum_eq_sum_of_fintype]

lemma bandGlue_mem_integralForms {l : ℕ} [Fact l.Prime] (φ : PadicPlace l)
    (hl : l.Coprime ϑ.1.normQ) {ζ : FormTuples j} (hζ : IsIntegralFormTuple φ ζ) :
    bandGlue j ϑ ζ ∈ LevelForm.integralForms φ := by
  -- All stabilisers are trivial, so `bandGlue ζ` is `M ^ l₁` times a plain sum of forms supported on
  -- one class, and it is enough to bound the gauge of each term.
  simp_rw [bandGlue_apply, classSum, finsum_eq_sum_of_fintype, smul_sum]
  refine sum_mem fun b _ ↦ sum_mem fun h _ g ↦ ?_
  simp only [classAut_gluingLevel_eq_bot j ϑ b.1.1, Subgroup.card_bot, Nat.cast_one, inv_one,
    one_smul]
  have h_M_mem : ↑D.M ∈ ((D.descentPair ϑ j).levelModulus 1 false).ideal :=
    D.ideal_untwistedModulus_eq_span.ge (by simp [← piM_mul_star, Ideal.mul_mem_right])
  -- The gauge of such a form is at most that of its vector `φ″ (h) · ζ (h°)`, and this is at most
  -- `‖M‖⁻¹ ^ l₁` times the gauges of the two integral factors. Default transparency is needed to
  -- recognise that product vector inside the form.
  grw (transparency := default) [weylGauge_smul, weylGauge_deltaForm_le isOfFinOrder_level_char,
    (splittingV j ϑ).weylGauge_cartanProduct_le h_M_mem (isGlued_glueLattice j ϑ b.1),
    weylGauge_bandFirst_le_one j ϑ _ _ l hl, hζ b]
  · simp [mul_inv_le_one]
  · simp [weylGauge]

lemma M_pow_denominatorExponent_band :
    (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 * (exp D.b *
      (card (ChoiceIndex j × D.SecondFactorClasses) * (exp D.b * D.chosenGroupOrder)) ^ 2) ≤
      exp (D.f * D.m * D.b * (D.logB * (Real.exp 1000))) := by
  have hM : (1 : ℝ) ≤ D.M := mod_cast NeZero.one_le
  have h_aut : 0 < D.chosenGroupOrder := NeZero.pos _
  set L : ℕ := card D.Φ * (D.t * (D.t * D.gap)) with hL
  have h_det (τ : NumberField.InfinitePlace D.E) :
      ∑ i ∈ range (card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ i ≤
        D.natB + D.offWeight + D.gap + D.m * D.gap := by grind [card_detIndex j τ]
  set e : ℕ := card D.Φ * (3 * D.m * (D.natB + D.offWeight + D.gap + D.m * D.gap)) + L with he
  have h_exponent : (splittingV j 1).denominatorExponent ≤ e := by
    grw [DividedSplitting.denominatorExponent, h_det, colsMinus_le]
    simp only [sum_const, Finset.card_range, card_univ, smul_eq_mul]
    grw [card_secondFactorIndex_le D]
    simp [he, hL, mul_add, ← Nat.succ_mul]
  have h_ring : Nat.card (D.untwistedModulus 2).ResidueRing ≤
      (D.M ^ 2) ^ (2 * Core.numInfPlaces (P.E D.towerExp)) :=
    Modulus.card_residueRing_le (D.ideal_untwistedModulus_eq_span.ge
      (by simp [← piM_mul_star, Ideal.mem_span_singleton])) (NeZero.pos _)
  have h_card : card (ChoiceIndex j × D.SecondFactorClasses) ≤
      (Nat.card (D.untwistedModulus 2).ResidueRing ^ card (FirstFactorIndex j)) ^ card
        D.CarrierIndex *
        (exp D.b * ((card D.FlatIndex ^ (2 * D.m)) ^ D.reducedHalfGap) ^ card D.Φ) * exp D.b := by
    -- Each of the two sets of classes has at most `exp b` elements.
    have h_flat : Nat.card (StdClasses (principalLevel D.FlatIndex (D.piM ^ 2))) ≤ exp D.b :=
      card_stdClasses_le_exp_of_le le_rfl (by
        grind [Fintype.card_fin, D.six_mul_r_le_n, D.hundred_mul_m_add_nine_lt_k, D.r_add_one])
    have h_second :
        Nat.card (StdClasses (principalLevel D.SecondFactorIndex (D.piM ^ 2))) ≤ exp D.b :=
      card_stdClasses_le_exp_of_le le_rfl (by
        grind [card_secondFactorIndex_le D, D.six_mul_r_le_n, D.t_eq_five_mul_r])
    nth_grw 1 [← h_flat]
    grw [← h_second]
    -- What is left counts the matrices, the two sets of classes and the selections of rows.
    simp [↓Nat.card_prod, ↓card_eq_nat_card (α := _ × _), Matrix, mul_assoc]
  -- The logarithms of the bounds on the number of matrices and of selections of rows.
  set a : ℝ := card D.CarrierIndex * (card (FirstFactorIndex j) *
    ((2 * Core.numInfPlaces (P.E D.towerExp) : ℕ) * (2 * log D.M))) with ha
  have h_rows : card D.Φ * (D.reducedHalfGap * ((2 * D.m : ℕ) * log (card D.FlatIndex))) ≤
      card D.Φ * (D.halfGap * ((2 * D.m : ℕ) * (card D.FlatIndex : ℝ))) := by
    grw [log_le_self (Nat.cast_nonneg _), reducedHalfGap, Nat.sub_le]
  have h_size : 2 * (e * log D.M) + (D.b + 2 * (a + (D.b +
      card D.Φ * (D.halfGap * ((2 * D.m : ℕ) * (card D.FlatIndex : ℝ)))) + D.b +
      (D.b + log D.chosenGroupOrder))) ≤ D.f * D.m * D.b * (D.logB * (Real.exp 1000)) := by
    -- Preserve the same log f on both sides as in bandFirstSize_sq_le_exp.
    have hf : (0 : ℝ) < D.f := by positivity
    have hf0 : 0 ≤ log (D.f : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_iff_ne_zero.mpr (by exact_mod_cast hf.ne'))
    let logf (u : Bool) : D.HasLogBound u D.f (log (D.f : ℝ)) := by
      constructor
      cases u <;> simp [Real.exp_log hf, abs_of_pos hf]
    simpa [ha, he, hL, D.t_eq_five_mul_r, card_firstFactorIndex j, add_assoc] using
      D.le_of_hasLogBound (by
      clear_aux_decl
      clear * - D hf0
      grind (splits := 99) [D.scale_inequalities])
  have h_flat_pos : 0 < card D.FlatIndex := Fintype.card_pos
  grw [h_exponent, h_card, h_ring]
  refine le_exp_of_log_le ?_
  grw [← h_size, ← h_rows]
  simp (disch := positivity) only [ha, log_mul, log_pow, log_exp, Nat.cast_pow, Nat.cast_ofNat,
    le_refl]

lemma weylNormSq_evalForm_productForm_band (ζ : FormTuples j) (σ : ℂ ≃+* ℂ)
    (p : ChoiceIndex j × D.SecondFactorClasses) (h : Gf D.E (FirstFactorIndex j))
    (g : Gf D.E (D.RowIndex ⊕ Fin D.t)) :
    weylNormSq (σ ∘ evalForm g ((splittingV j 1).productForm (glueLattice j 1 p.1) (h, p.2.out)
        (bandFirst j 1 p.1 h) (ζ p))) ≤
      D.chosenGroupOrder ^ 2 * (exp (D.f * D.m * D.b * (D.logB * (Real.exp 1000))) * formTupleNormSq σ ζ) := by
  obtain ⟨h_plus, h_minus⟩ := (splittingV j 1).hasColumnsBelow
  let V := splittingV j 1
  let x : Gf D.E (D.RowIndex ⊕ Fin D.t) := U.block V.ε (h, p.2.out) * (glueLattice j 1 p.1).point
  let a : ℕ := Nat.card (classAut stdEmbFin.range (D.descentPair (1 : D.Twist) j).levelGroup x)
  have h_aut : a ≤ D.chosenGroupOrder :=
    Nat.le_of_dvd (NeZero.pos _) (D.card_classAut_dvd_chosenGroupOrder
      (card_rowIndex_sum_fin_le_two_mul_n D) levelOf_le_stdLevel x)
  have h_map : σ ∘ cartanProduct V.ε 1 (bandFirst j 1 p.1 h) (ζ p) =
      cartanProduct V.ε 1 (σ ∘ bandFirst j 1 p.1 h) (σ ∘ ζ p) :=
    map_cartanProduct h_plus h_minus V.ε (bandFirst j 1 p.1 h) (ζ p) σ.toRingHom
  have h_first : weylNormSq (σ ∘ bandFirst j 1 p.1 h) ≤ exp (D.f * D.m * D.b * (D.logB * (Real.exp 1000))) :=
    weylNormSq_bandFirst_le j p.1 h σ
  have h_second : weylNormSq (σ ∘ ζ p) ≤ formTupleNormSq σ ζ :=
    single_le_sum (fun q _ ↦ weylNormSq_nonneg (σ ∘ ζ q)) (mem_univ p)
  -- A form supported on one class costs the order of a stabiliser, and the norm of the product
  -- vector is the product of the norms.
  calc _ ≤ a ^ 2 * weylNormSq (σ ∘ cartanProduct V.ε 1 (bandFirst j 1 p.1 h) (ζ p)) :=
        weylNormSq_deltaForm_le isOfFinOrder_level_char σ x _ g
    _ = a ^ 2 * (weylNormSq (σ ∘ bandFirst j 1 p.1 h) * weylNormSq (σ ∘ ζ p)) :=
        by rw [h_map, weylNormSq_cartanProduct h_plus h_minus]
    _ ≤ _ := mul_le_mul (by gcongr)
        (mul_le_mul h_first h_second (weylNormSq_nonneg _) (exp_pos _).le)
        (mul_nonneg (weylNormSq_nonneg _) (weylNormSq_nonneg _)) (sq_nonneg _)

lemma normSqAt_bandGlue_le (ζ : FormTuples j) (σ : ℂ ≃+* ℂ) :
    (bandGlue j (1 : D.Twist) ζ).normSqAt σ ≤
      exp (2 * (D.f * D.m * D.b * (D.logB * (Real.exp 1000)))) * formTupleNormSq σ ζ := by
  -- Each value of each term of `bandGlue ζ` has norm at most `√(chosenGroupOrder ^ 2 * S)`. The norm of
  -- a sum is at most its number of terms times this; `M_pow_denominatorExponent_band`
  -- collects these numbers and `M ^ l₁`.
  rw [two_mul, exp_add, mul_assoc]
  set S : ℝ := exp (D.f * D.m * D.b * (D.logB * (Real.exp 1000))) * formTupleNormSq σ ζ
  have hS : 0 ≤ S := by simp [S, formTupleNormSq, exp_pos, Finset.sum_nonneg]
  let v (g : Gf D.E (D.RowIndex ⊕ Fin D.t)) := ∑ p : ChoiceIndex j × D.SecondFactorClasses,
    stdClassSum (gluingLevel j 1 p.1.1) fun h ↦ evalForm g ((splittingV j 1).productForm
      (glueLattice j 1 p.1) (h, p.2.out) (bandFirst j 1 p.1 h) (ζ p))
  set N : ℕ := card (ChoiceIndex j × D.SecondFactorClasses)
  set c : ℝ := (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 with hc
  let K : Subgroup (Gf D.E (D.RowIndex ⊕ Fin D.t)) := (D.descentPair (1 : D.Twist) j).levelGroup
  have h_value (g : Gf D.E (D.RowIndex ⊕ Fin D.t)) :
      √(weylNormSq (σ ∘ v g)) ≤ N • (exp D.b * √(D.chosenGroupOrder ^ 2 * S)) := by
    refine (sqrt_weylNormSq_sum_le ..).trans (sum_le_card_nsmul _ _ _ fun p _ ↦ ?_)
    grw [← card_stdClasses_le_exp_of_le (principalLevel_le_gluingLevel j p.1)
      (card_firstFactorIndex_le_two_mul_n j)]
    exact sqrt_weylNormSq_classSum_le σ fun h ↦
      sqrt_le_sqrt (weylNormSq_evalForm_productForm_band j ζ σ p h g)
  have h_classes : Nat.card (DoubleCosets stdRatPoints K) ≤ exp D.b :=
    card_stdClasses_le_exp_of_le (principalLevel_le_levelOf (piM_sq_mem_placeAt_descentPair_one j))
      (card_rowIndex_sum_fin_le_two_mul_n D)
  calc (bandGlue j (1 : D.Twist) ζ).normSqAt σ
      = c * classSum stdRatPoints K fun g ↦ weylNormSq (σ ∘ v g) := by
        simp only [bandGlue_apply, LevelForm.normSqAt, apply_eq_evalForm]
        simp [hc, v, K, ← mul_classSum, map_classSum]
    _ ≤ c * (exp D.b * (N • (exp D.b * √(D.chosenGroupOrder ^ 2 * S))) ^ 2) := by
        grw [classSum_le_card_mul_sq h_value, h_classes]
    _ = c * (exp D.b * (N * (exp D.b * D.chosenGroupOrder)) ^ 2) * S := by
        simp (disch := positivity) [mul_pow, sq_sqrt, mul_assoc]
    _ ≤ exp (D.f * D.m * D.b * (D.logB * (Real.exp 1000))) * S := by
        grw [M_pow_denominatorExponent_band j]

def bandRescale := star (bandFirstScale j / firstFactorScale j)

lemma bandRescale_ne : bandRescale j ≠ 0 :=
  star_ne_zero.mpr (div_ne_zero (bandFirstScale_ne_zero j) (firstFactorScale_ne_zero j))

lemma bandFirst_eq (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
    bandFirst j ϑ i h = bandRescale j • firstFactor j ϑ i h := by
  unfold bandFirst bandRescale firstFactor
  rw [← star_smul,smul_smul,div_mul_cancel₀ _ (firstFactorScale_ne_zero j)]

set_option backward.isDefEq.respectTransparency false in
lemma bandGlue_eq :
    bandGlue j ϑ = bandRescale j • glue j ϑ := by
  apply LinearMap.ext
  intro ζ
  rw [bandGlue_apply,LinearMap.smul_apply,glue_apply]
  simp [bandFirst_eq, DividedSplitting.productForm, ↓classAut_gluingLevel_eq_bot, smul_comm (bandRescale j),
    ← smul_sum, classSum, ↓finsum_eq_sum_of_fintype]

end New.Rows
end
end

section
namespace New.Data

open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder

variable {P : Parameters} {D : Data P}

noncomputable def bandOp (j : D.LiftIndex) (ϑ : D.Twist) : End ℂ (D.descentPair ϑ j).FormV :=
  (D.chosenGroupOrder * hookNumberMinus j ^ 2 : ℂ) •
    bandGlue j ϑ ∘ₗ (bandGlue j ϑ).adjoint

lemma bandOp_eq_sum {j : D.LiftIndex} {ϑ : D.Twist} {f : TightFrameIndex j → FormTuples j}
    (h_frame : ∀ ζ : FormTuples j,
      ∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a = (hookNumberMinus j : ℂ) ^ 2 • ζ)
    (φ : (D.descentPair ϑ j).FormV) :
    bandOp j ϑ φ = ∑ a : TightFrameIndex j,
      (D.chosenGroupOrder • inner ℂ (bandGlue j ϑ (f a)) φ) • bandGlue j ϑ (f a) := by
  have h_sum : ∑ a : TightFrameIndex j, inner ℂ (bandGlue j ϑ (f a)) φ • bandGlue j ϑ (f a) =
      (hookNumberMinus j : ℂ) ^ 2 • bandGlue j ϑ ((bandGlue j ϑ).adjoint φ) := by
    simp only [← adjoint_inner_right, ← map_smul, ← map_sum, h_frame]
  simp [bandOp, mul_smul, nsmul_eq_mul, ← smul_sum, ← h_sum]

/-- Let `ϑ` be a twist (a tame character of `U(1)`, ramified at a finite set `Q` of places), `l` a
prime that does not divide the product `ϑ.normQ` of the norms of the places in `Q`, and `ι` a ring
homomorphism `ℂ → ℂ_[l]`. A form on `V_j`, the target of the `j`-th lift, is integral at `ι`
(`integralForms ι`) if for every `g` the vector `g⁻¹ ι (φ g)` has coordinates of norm at most `1`.
The operator `bandOp j ϑ`, an integer multiple of the gluing map `bandGlue j ϑ` after its adjoint,
takes integral forms to integral forms. -/
lemma bandOp_mem_integralForms {j : D.LiftIndex} {ϑ : D.Twist} {l : ℕ} [Fact l.Prime]
    (ι : PadicPlace l) (hl : l.Coprime ϑ.normQ) {φ : (D.descentPair ϑ j).FormV}
    (hφ : φ ∈ integralForms ι) :
    bandOp j ϑ φ ∈ integralForms ι := by
  -- Take the frame `f` at representatives that are integral above `l`. The forms `φ′ = bandGlue (f a)`
  -- are integral at `ι` and at its conjugate, so the coefficients `n_Aut ⟨φ′, φ⟩` are integral.
  have h_exists (c : D.SecondFactorClasses) : ∃ γ : U (stdSpace D.E D.SecondFactorIndex).J,
      (stdSpace D.E D.SecondFactorIndex).embFin γ * c.out ∈ integralAbove D.SecondFactorIndex l :=
    (exists_mul_mem_integralAbove l c.out 1).imp fun _ ↦ And.left
  choose δ hδ using h_exists
  obtain ⟨f, h_frame, h_coord, -⟩ := exists_tight_frame_formTuples j δ
  have h_int (ι' : PadicPlace l) (a : TightFrameIndex j) :
      bandGlue j ϑ (f a) ∈ integralForms ι' := by
    refine bandGlue_mem_integralForms j ϑ ι' hl fun b ↦ ?_
    obtain ⟨z, hz⟩ : ∃ z : WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℤ,
        (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0 (δ b.2)
          (star (f a b)) = Int.cast ∘ z := h_coord a b.1 b.2
    -- The gauge at a rational translate is the gauge of the translated vector.
    rw [← weylGauge_embFin, weylGauge_le_one_iff (ι := ⟨ι'.ιₚ.comp conj⟩) _ (hδ b.2), hz]
    simp [IsUltrametricDist.norm_intCast_le_one]
  rw [bandOp_eq_sum h_frame]
  refine sum_mem fun a _ ↦ ?_
  have h_conj : bandGlue j ϑ (f a) ∈ integralForms ⟨ι.ιₚ.comp conj⟩ := h_int _ a
  have h_coeff : ‖ι.ιₚ (D.chosenGroupOrder • inner ℂ (bandGlue j ϑ (f a)) φ)‖ ≤ 1 :=
    (bandGlue j ϑ (f a)).norm_nsmul_inner_le_one φ ι (D.card_classAut_dvd_chosenGroupOrder
      (card_rowIndex_sum_fin_le_two_mul_n D) levelOf_le_stdLevel) h_conj hφ
  exact (integralForms ι).smul_mem ⟨_, h_coeff⟩ (h_int ι a)

lemma bandFrame_le (j : D.LiftIndex) :
    Fintype.card (ChoiceIndex j × D.SecondFactorClasses) *
        (Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hookNumberMinus j ^ 2) : ℝ) ^ 2 ≤
      exp (2 * (D.f * D.m * D.b * (D.logB * (Real.exp 1000)))) := by
  set A : ℝ := D.f * D.m * D.b * (D.logB * (Real.exp 1000)) with hA
  set N : ℝ := Nat.cast (Fintype.card (ChoiceIndex j × D.SecondFactorClasses))
  have h_aut : (1 : ℝ) ≤ D.chosenGroupOrder := mod_cast NeZero.one_le
  have h_hook : (0 : ℝ) < hookNumberMinus j := Int.cast_pos.2 hookNumber_pos
  have h_classes : (N * D.chosenGroupOrder) ^ 2 ≤ exp A := by
    have hM : (1 : ℝ) ≤ D.M := mod_cast NeZero.one_le
    have hb : 1 ≤ exp D.b := one_le_exp (exp_pos _).le
    -- `M_pow_denominatorExponent_band` has further factors `M` and `exp b`, all of which
    -- are at least `1`.
    calc (N * D.chosenGroupOrder) ^ 2
      _ = (1 ^ (splittingV j 1).denominatorExponent) ^ 2 *
        (1 * (N * (1 * D.chosenGroupOrder)) ^ 2) := by simp
      _ ≤ (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 *
          (exp D.b * (N * (exp D.b * D.chosenGroupOrder)) ^ 2) := by gcongr
      _ ≤ exp A := M_pow_denominatorExponent_band j
  have h_root : N * D.chosenGroupOrder ≤ exp (A / 2) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    rwa [← exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
  have h_card : N ≤ exp (A / 2) := (le_mul_of_one_le_right (Nat.cast_nonneg _) h_aut).trans h_root
  have h_pow_x_le : 6 * D.x ^ 999 ≤ A / 2 := by simpa [hA] using D.le_of_hasLogBound
  calc
    _ = N * (N * D.chosenGroupOrder) ^ 2 * (Nat.card (ColumnFilling (fun _ ↦ D.SecondFactorIndex)
        (untwistedDescentPair j).colsMinus) * hookNumberMinus j ^ 2) ^ 2 := by
      rw [Fintype.card_prod _ (ColumnFilling _ _), Nat.card_eq_fintype_card, Nat.cast_mul]
      ring
    _ ≤ exp (A / 2) * exp A * (exp (D.x ^ 999) * exp (D.x ^ 999) ^ 2) ^ 2 := by
      grw [h_classes, h_card, card_columnFilling_colsMinus_le, hookNumberMinus_le]
    _ = exp (A / 2 + A + 6 * D.x ^ 999) := by
      simp only [← exp_nat_mul, ← exp_add]
      ring_nf
    _ ≤ exp (2 * A) := exp_le_exp.2 (by linarith)

lemma normSqAt_bandOp_le (j : D.LiftIndex) (φ : (D.descentPair (1 : D.Twist) j).FormV)
    (σ : ℂ ≃+* ℂ) :
    (bandOp j 1 φ).normSqAt σ ≤
      exp (3 * (D.f * D.m * D.b * (D.logB * (Real.exp 1000)))) ^ 2 * φ.normSqAt σ := by
  -- `U_1 φ` is glued from the tuple `∑ c a • f a` with `c a = n_Aut ⟨bandGlue (f a), φ⟩`.
  -- Cauchy–Schwarz bounds `σ (c a)`, and there are few terms.
  set A : ℝ := D.f * D.m * D.b * (D.logB * (Real.exp 1000))
  obtain ⟨f, h_frame, h_norm⟩ : ∃ f : TightFrameIndex j → FormTuples j,
      (∀ ζ : FormTuples j,
        ∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a = (hookNumberMinus j : ℂ) ^ 2 • ζ) ∧
      ∀ (a : TightFrameIndex j) (τ : ℂ ≃+* ℂ),
        formTupleNormSq τ (f a) ≤ (hookNumberMinus j : ℝ) ^ 2 :=
    (exists_tight_frame_formTuples j 1).imp fun _ h ↦ h.imp_right And.right
  -- `formTupleNormSq` is the sum of the Gram norms `weylNormSq` of the values of a tuple.
  let hk : ℝ := hookNumberMinus j
  let c (a : TightFrameIndex j) : ℂ := D.chosenGroupOrder • inner ℂ (bandGlue j 1 (f a)) φ
  let S : ℝ := exp (2 * A) * φ.normSqAt σ
  have h_hook : 0 < hk := Int.cast_pos.2 hookNumber_pos
  have h_normSq_nonneg : 0 ≤ φ.normSqAt σ := φ.normSqAt_nonneg σ
  have h_coeff (a : TightFrameIndex j) : ‖σ (c a)‖ ≤ D.chosenGroupOrder * (√S * hk) := by
    calc ‖σ (c a)‖
      _ = D.chosenGroupOrder * ‖σ (inner ℂ (bandGlue j 1 (f a)) φ)‖ := by
        rw [map_nsmul, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
      _ ≤ D.chosenGroupOrder * (√(φ.normSqAt σ) * √(exp (2 * A) * hk ^ 2)) := by
        grw [norm_map_inner_le, normSqAt_bandGlue_le, h_norm]
      _ = _ := by
        rw [sqrt_mul (exp_pos _).le, sqrt_mul (exp_pos _).le, sqrt_sq h_hook.le]
        ring
  have h_value (b : ChoiceIndex j × D.SecondFactorClasses) :
      √(weylNormSq (σ ∘ (∑ a : TightFrameIndex j, c a • f a) b)) ≤
        Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hk ^ 2) * √S := by
    have h_term (a : TightFrameIndex j) :
        √(weylNormSq (σ ∘ (c a • f a b))) ≤ D.chosenGroupOrder * hk ^ 2 * √S := by
      have h_single : weylNormSq (σ ∘ f a b) ≤ formTupleNormSq σ (f a) :=
        single_le_sum (fun b _ ↦ weylNormSq_nonneg (σ ∘ f a b)) (mem_univ b)
      calc √(weylNormSq (σ ∘ (c a • f a b)))
        _ = ‖σ (c a)‖ * √(weylNormSq (σ ∘ f a b)) := by
          rw [weylNormSq_comp_smul, sqrt_mul (sq_nonneg _), sqrt_sq (norm_nonneg _)]
        _ ≤ D.chosenGroupOrder * (√S * hk) * √(hk ^ 2) := by grw [h_coeff, h_single, h_norm a σ]
        _ = _ := by
          rw [sqrt_sq h_hook.le]
          ring
    rw [WithLp.ofLp_sum, Finset.sum_apply, mul_assoc, ← nsmul_eq_mul]
    exact (sqrt_weylNormSq_sum_le σ univ _).trans (sum_le_card_nsmul _ _ _ fun a _ ↦ h_term a)
  have h_tupleNormSq : formTupleNormSq σ (∑ a : TightFrameIndex j, c a • f a) ≤
      Fintype.card (ChoiceIndex j × D.SecondFactorClasses) *
        (Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hk ^ 2)) ^ 2 * S := by
    rw [mul_assoc, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun b _ ↦ ?_
    grw [(sqrt_le_left (by positivity)).1 (h_value b), mul_pow, sq_sqrt (by positivity)]
  calc
    _ = (bandGlue j 1 (∑ a : TightFrameIndex j, c a • f a)).normSqAt σ := by
      simp only [bandOp_eq_sum h_frame, map_sum, map_smul, c]
    _ ≤ exp (2 * A) * (exp (2 * A) * S) := by
      grw [normSqAt_bandGlue_le, h_tupleNormSq, bandFrame_le]
    _ = _ := by
      simp only [S, ← exp_nat_mul, ← mul_assoc, ← exp_add]
      ring_nf

/-- Since the same normalization is used at every twist, a single positive
scalar multiplies the whole family of operators. -/
lemma bandOp_eq (j : D.LiftIndex) (ϑ : D.Twist) :
    bandOp j ϑ = ((‖bandRescale j‖:ℂ)^2) • comparisonOp j ϑ := by
  obtain ⟨f,hf,-⟩ := exists_tight_frame_formTuples j 1
  apply LinearMap.ext
  intro φ
  rw [bandOp_eq_sum hf,LinearMap.smul_apply,comparisonOp_eq_sum hf,smul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [bandGlue_eq,LinearMap.smul_apply,inner_smul_left,← Complex.conj_mul']
  simp only [nsmul_eq_mul,smul_smul]
  congr 1
  ring

end New.Data
end

section
namespace New.Data

open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder

variable {P : Parameters} {D : Data P}

/-- Comparison is stable under a common positive scalar, provided the new
operator independently satisfies the integral and archimedean bounds. -/
lemma positive_family {j : D.LiftIndex}
    {U V : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV}
    (hU : IsComparisonOperator j U) {a : ℂ} (ha : 0 < a)
    (he : ∀ ϑ, V ϑ = a • U ϑ)
    (hint : ∀ (ϑ : D.Twist) (l : ℕ) [Fact l.Prime] (ι : PadicPlace l),
      l.Coprime ϑ.normQ → ∀ φ ∈ integralForms ι, V ϑ φ ∈ integralForms ι)
    (harch : ∀ (φ : (D.descentPair (1 : D.Twist) j).FormV) (σ : ℂ ≃+* ℂ),
      (V 1 φ).normSqAt σ ≤ exp (3 * (D.f * D.m * D.b * (D.logB * exp 1000))) ^ 2 *
        φ.normSqAt σ) :
    IsComparisonOperator j V := by
  refine ⟨hU.ratio_ne_zero, ?_, ?_, hint, ?_⟩
  · obtain ⟨W,hpos,hid⟩ := hU.exists_inner_eq
    refine ⟨a • W, ?_, ?_⟩
    · intro y hy
      rw [LinearMap.smul_apply,inner_smul_right]
      exact mul_pos ha (hpos y hy)
    intro ϑ u v
    rw [he ϑ,LinearMap.smul_apply,inner_smul_right,hid ϑ u v,LinearMap.smul_apply,
      inner_smul_right]
    exact mul_left_comm a _ _
  · intro ϑ z w hw hs
    rw [he ϑ,LinearMap.smul_apply]
    exact Submodule.smul_mem _ a (hU.isOrthogonalToFalseLifts ϑ z w hw hs)
  · intro φ σ
    have hx : 0 < D.logX₁ := HasLogBound.pos D
    have hL : 0 < D.logB := HasLogBound.pos D
    have hb : 0 < D.b := HasLogBound.pos D
    refine (harch φ σ).trans (mul_le_mul_of_nonneg_right ?_ (φ.normSqAt_nonneg σ))
    exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left hx.le) hL.le) (by positivity)) (by norm_num))) _

theorem band_comparison (j : D.LiftIndex) : IsComparisonOperator j (bandOp j) := by
  have hp : 0 < (‖bandRescale j‖:ℂ) := Complex.zero_lt_real.2
    (norm_pos_iff.2 (bandRescale_ne j))
  exact positive_family (isComparisonOperator_comparisonOp j) (pow_pos hp 2) (bandOp_eq j)
    (fun _ _ _ ι hl _ hφ => bandOp_mem_integralForms ι hl hφ) (normSqAt_bandOp_le j)

lemma band_det (j : D.LiftIndex)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (liftCompression (bandOp j) 1).det‖ ≤
      exp (finrank ℂ (D.goodForms (D.spaceW j)) * (3 * (D.f * D.m * D.b * (D.logB * (Real.exp 1000))))) := by
  rw [exp_nat_mul, ← finrank_range_goodLift j 1]
  refine norm_map_det_le_pow σ.toRingHom _ fun α z hz ↦ ?_
  have hz_pos : 0 < normSqAt z.1 σ := normSqAt_pos (Subtype.coe_ne_coe.2 hz.2) σ
  -- `U_1 z` is orthogonal to the false lifts, so projecting it does not raise its norm at `σ`.
  have h_proj : normSqAt ((D.goodLift (1 : D.Twist) j).range.starProjection (bandOp j 1 z)) σ ≤
      normSqAt (bandOp j 1 z) σ :=
    normSqAt_starProjection_range_goodLift_le ((band_comparison j).isOrthogonalToFalseLifts 1 z) σ
  have h_eigen : (D.goodLift (1 : D.Twist) j).range.starProjection (bandOp j 1 z) = α • z.1 :=
    congrArg Subtype.val hz.apply_eq_smul
  rw [h_eigen, normSqAt_smul] at h_proj
  have h_sq : ‖σ α‖ ^ 2 ≤ exp (3 * (D.f * D.m * D.b * (D.logB * (Real.exp 1000)))) ^ 2 :=
    le_of_mul_le_mul_right (h_proj.trans (normSqAt_bandOp_le j z σ)) hz_pos
  exact le_of_sq_le_sq h_sq (exp_pos _).le

end New.Data
end

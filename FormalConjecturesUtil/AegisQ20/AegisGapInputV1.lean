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
Q17 `2a1031fa`, research/rh/aegis_math/evidence/sample_gap/AegisSampleGapV1.lean,
without `zeroFreeHalfPlane_iff_samples`.
Drive patch `AEGIS-TwistEdge-2712`; local replay in research/rh/aegis_math/HANDOFF.md §5
(TWIST-EDGE-01, TWIST-EDGE-02).
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisMeshV1

@[expose] public section

/-!
# What `SampleInput` says about zeros

`AegisZeroFreeSampleV1` (HANDOFF §5 Q16) proves `ZeroFreeHalfPlane (1/2) → SampleInput`. This module
proves the two halves of the converse and names the gap.

* `untwisted_of_samples`: `SampleInput` gives `entireL ψ s ≠ 0` for every character `ψ` mod `18480`
  and `re s > 1/2`, i.e. GRH for the characters mod `18480` (the principal one gives RH). The proof
  is `zero_exclusion` (`AegisMeshV1`) with its last step dropped; the twist is chosen by
  `exists_entireL_quadTwist_ne_zero` (`Lib.Analytic.QuadraticTwist`, Alpöge et al.).
* `twistFree_of_samples`: under `SampleInput`, if no twist `ψ χ_d` vanishes at a real point right of
  `c` (`1/2 ≤ c < 1`), none vanishes anywhere right of `c`. The residue of the numerator at `s` is
  the mean of the twisted orders minus the untwisted ones (`tendsto_sub_mul_logDerivMean`), the cap
  makes the numerator regular at `s` (`germ`), and the untwisted orders vanish by the first item.
  `exists_real_zero_of_samples` is the contrapositive.
* `RealTwistFree` says that no twist vanishes at a real point `x > 1/2`; only `x < 1` matters
  (`realTwistFree_iff`). Q17 also proves `zeroFreeHalfPlane_iff_samples :
  ZeroFreeHalfPlane (1/2) ↔ SampleInput ∧ RealTwistFree`; it needs `AegisZeroFreeSampleV1`,
  which Q20 does not have, so it is not part of this module.

The cap argument (`edge_regular`) rules out real poles of negative residue only. A real zero of a
twist gives a positive residue, so whether `SampleInput` alone implies `RealTwistFree` is not
decided here. Nothing here proves `SampleInput`, `RealTwistFree` or a zero-free region.
-/

noncomputable section

open Complex Filter Topology Finset
open scoped ComplexOrder

namespace AegisOmega.SampleGap

open New AegisOmega.Discrete AegisOmega.Discrete.Lift

section Cap

variable {d q : ℕ} [Fact d.Prime] [NeZero q] {β : ℝ}

/-- The decomposition used in `no_zero_of_cap`: from the cap, the positive and negative parts of
`volume d q` both have abscissa at most `β + 1`, provided no twist vanishes on the real axis
right of `β`. -/
lemma parts_of_cap (hd : d ≠ 2) (hcop : q.Coprime d) (hb : 1/2 ≤ β)
    (h : Cap (volume d q) β) (ht : ∀ x : ℝ, β < x → twistFree d q x) :
    ∃ f g : ℕ → ℂ, embed (volume d q) = f - g ∧
      LSeries.abscissaOfAbsConv f ≤ ((β+1:ℝ):EReal) ∧
      LSeries.abscissaOfAbsConv g ≤ ((β+1:ℝ):EReal) := by
  let a := volume d q
  let b := surplus a - a
  have he : embed a = embed (surplus a) - embed b := by ext n; simp [embed,b]
  have hp : 0 ≤ embed b := by
    intro n
    have hle : a n ≤ surplus a n := le_max_left _ _
    exact nonneg_iff.mpr ⟨by simpa only [embed,b,Pi.sub_apply,ofReal_re] using sub_nonneg.mpr hle,
      by simp [embed]⟩
  have hh : Moderate 1 b := by
    have hh' : Moderate 1 a := (slope_small d q (offset d q)).next
    obtain ⟨C,hc,hr⟩ := hh'
    refine ⟨C,hc,?_⟩
    intro n hn
    refine le_trans (b := |a n|) ?_ (hr n hn)
    simp only [b,Pi.sub_apply,surplus]
    rcases le_total (a n) 0 with hn'|hn'
    · simp [max_eq_right hn']
    · simp [max_eq_left hn']
  have hplus := cap_convergence h
  have hv := negative_part hd hcop he hp hb hplus (hh.abscissa.trans_lt (EReal.coe_lt_top _)) ht
  exact ⟨_, _, he, hplus, hv⟩

/-- `no_zero_of_cap` without its last step: no `entireL ψ` vanishes at `s`, not only `ζ`. -/
theorem untwisted_free_of_cap (hd : d ≠ 2) (hcop : q.Coprime d) (hb : 1/2 ≤ β)
    (h : Cap (volume d q) β) (ht : ∀ x : ℝ, β < x → twistFree d q x)
    {s : ℂ} (hs : β < s.re) (hu : twistFree d q s) :
    ∀ ψ : DirichletCharacter ℂ q, entireL ψ s ≠ 0 := by
  obtain ⟨f, g, he, hf, hg⟩ := parts_of_cap hd hcop hb h ht
  exact no_zero_inside hd hcop he hb hf hg hs hu

/-- With the same cap, and no untwisted zero at `s`, no twist vanishes at `s` either: the residue
of the numerator at `s` is the mean of the twisted orders, and the numerator is regular there. -/
theorem twistFree_of_cap (hd : d ≠ 2) (hcop : q.Coprime d) (hb : 1/2 ≤ β)
    (h : Cap (volume d q) β) (ht : ∀ x : ℝ, β < x → twistFree d q x)
    {s : ℂ} (hs : β < s.re) (hz : ∀ ψ : DirichletCharacter ℂ q, entireL ψ s ≠ 0) :
    twistFree d q s := by
  obtain ⟨f, g, he, hf, hg⟩ := parts_of_cap hd hcop hb h ht
  have h0 : Tendsto (fun z : ℂ => (z - s) * numerator d q z) (𝓝[≠] s) (𝓝 0) := by
    have hc : ContinuousAt (fun z => (z - s) * output f g z) s :=
      (continuousAt_id.sub continuousAt_const).mul (analytic_output hf hg hs).continuousAt
    refine Tendsto.congr' ?_ (show Tendsto (fun z => (z - s) * output f g z) (𝓝[≠] s) (𝓝 0) from ?_)
    · filter_upwards [germ d q hd hcop he hb hf hg hs] with z hz using by rw [hz]
    · simpa only [sub_self, zero_mul] using hc.continuousWithinAt (s := {s}ᶜ) |>.tendsto
  have h2 : Tendsto (fun z : ℂ => (z - s) * residual d q z) (𝓝[≠] s) (𝓝 0) := by
    have hc : ContinuousAt (fun z => (z - s) * residual d q z) s :=
      (continuousAt_id.sub continuousAt_const).mul
        (residual_analytic d q (hb.trans_lt hs)).continuousAt
    simpa only [sub_self, zero_mul] using hc.continuousWithinAt (s := {s}ᶜ) |>.tendsto
  have h3 := (tendsto_sub_mul_logDerivMean (d := d) (q := q) s).add h2
  have hu0 : ∀ ψ : DirichletCharacter ℂ q, analyticOrderNatAt (entireL ψ) s = 0 :=
    fun ψ => (analyticOrderNatAt_entireL_eq_zero_iff _ _).mpr (hz ψ)
  simp only [hu0, Nat.cast_zero, sub_zero, add_zero] at h3
  have h4 : Tendsto (fun z : ℂ => (z - s) * numerator d q z) (𝓝[≠] s)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL (quadTwist ψ d)) s : ℂ)) / q.totient)) := by
    refine h3.congr fun z => ?_
    simp only [numerator]
    ring
  have hlim := tendsto_nhds_unique h4 h0
  have hφ : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hsum : ∑ ψ : DirichletCharacter ℂ q, analyticOrderNatAt (entireL (quadTwist ψ d)) s = 0 := by
    have := (div_eq_zero_iff.mp hlim).resolve_right hφ
    exact_mod_cast this
  intro ψ
  rw [← analyticOrderNatAt_entireL_eq_zero_iff]
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f := fun χ : DirichletCharacter ℂ q =>
    analyticOrderNatAt (entireL (quadTwist χ d)) s) (fun _ _ => Nat.zero_le _)
    (mem_univ ψ)).trans hsum.le)

end Cap

section Samples

/-- An exponent strictly between `max c (1/2)` and `min (re s) 1`. -/
lemma exists_exponent {c : ℝ} (hc : c < 1) {s : ℂ} (hs : c < s.re) (hs' : 1/2 < s.re) :
    ∃ β : ℝ, 1/2 < β ∧ c ≤ β ∧ β < s.re ∧ β < 1 := by
  refine ⟨(max c (1/2) + min s.re 1) / 2, ?_, ?_, ?_, ?_⟩
  · have h1 : 1/2 ≤ max c (1/2) := le_max_right _ _
    have h2 : 1/2 < min s.re 1 := lt_min hs' (by norm_num)
    linarith
  · have h1 : c ≤ max c (1/2) := le_max_left _ _
    have h2 : c < min s.re 1 := lt_min hs hc
    linarith
  · have h1 : max c (1/2) < s.re := max_lt hs hs'
    have h2 : min s.re 1 ≤ s.re := min_le_left _ _
    linarith
  · have h1 : max c (1/2) < 1 := max_lt hc (by norm_num)
    have h2 : min s.re 1 ≤ 1 := min_le_right _ _
    linarith

/-- **`SampleInput` gives GRH for the characters mod `18480`.** The proof is `zero_exclusion`
with its last step dropped: the twist is chosen by `exists_entireL_quadTwist_ne_zero`. -/
theorem untwisted_of_samples (h : SampleInput) (ψ : DirichletCharacter ℂ 18480) {s : ℂ}
    (hs : 1/2 < s.re) : entireL ψ s ≠ 0 := by
  obtain ⟨β, hβ, -, hβs, hβ1⟩ := exists_exponent (c := 1/2) (by norm_num) hs hs
  have hunit : IsUnit (↑(9239:ℕ):ZMod 18480) := (ZMod.isUnit_iff_coprime _ _).mpr (by decide)
  obtain ⟨d, hd, hclean⟩ := exists_entireL_quadTwist_ne_zero |s.im| hβ hunit
    (fun _ h' => residue_class (in_class h'))
  have hd' := in_class hd
  obtain ⟨-, hcop⟩ := residue_class hd'
  have : Fact (d:ℕ).Prime := ⟨d.2⟩
  have hd₂ : (d:ℕ) ≠ 2 := by omega
  exact untwisted_free_of_cap hd₂ hcop hβ.le (cap_of_corners hβ.le (h d hd' β hβ hβ1))
    (fun x hx ψ => hclean ψ (x:ℂ) hx.le (by simp)) hβs (fun ψ => hclean ψ s hβs.le le_rfl) ψ

/-- **A twist zero is shadowed by a real one.** Under `SampleInput`, if no twist `ψ χ_d` vanishes
at a real point right of `c` (`1/2 ≤ c < 1`), none vanishes anywhere right of `c`. -/
theorem twistFree_of_samples (h : SampleInput) {d : ℕ} [Fact d.Prime] (hd : d % 18480 = 9239)
    {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1) (hr : ∀ x : ℝ, c < x → twistFree d 18480 x)
    {s : ℂ} (hs : c < s.re) : twistFree d 18480 s := by
  have hs' : 1/2 < s.re := hc.trans_lt hs
  obtain ⟨β, hβ, hcβ, hβs, hβ1⟩ := exists_exponent hc1 hs hs'
  obtain ⟨-, hcop⟩ := residue_class hd
  have hd₂ : d ≠ 2 := by omega
  exact twistFree_of_cap hd₂ hcop hβ.le (cap_of_corners hβ.le (h d hd β hβ hβ1))
    (fun x hx => hr x (hcβ.trans_lt hx)) hβs (fun ψ => untwisted_of_samples h ψ hs')

/-- The contrapositive: under `SampleInput`, a zero `ρ` of a twist with `re ρ > 1/2` forces, for
every `c < re ρ`, a real zero of a twist of the same `d` right of `c`. -/
theorem exists_real_zero_of_samples (h : SampleInput) {d : ℕ} [Fact d.Prime]
    (hd : d % 18480 = 9239) {ψ : DirichletCharacter ℂ 18480} {ρ : ℂ}
    (hρ : entireL (quadTwist ψ d) ρ = 0) {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1) (hcρ : c < ρ.re) :
    ∃ x : ℝ, c < x ∧ ∃ ψ' : DirichletCharacter ℂ 18480, entireL (quadTwist ψ' d) x = 0 := by
  by_contra! hno
  exact twistFree_of_samples h hd hc hc1 (fun x hx ψ' => hno x hx ψ') hcρ ψ hρ

/-- No twist of a prime `d ≡ 9239 mod 18480` vanishes at a real point `x > 1/2`. -/
def RealTwistFree : Prop :=
  ∀ (d : ℕ) [Fact d.Prime], d % 18480 = 9239 → ∀ x : ℝ, 1/2 < x → twistFree d 18480 x

/-- On `re s ≥ 1` no twist vanishes (Mathlib's `LFunction_ne_zero_of_one_le_re`; the twists are
not principal). -/
lemma twistFree_of_one_le {d : ℕ} [Fact d.Prime] (hd : d % 18480 = 9239) {s : ℂ}
    (hs : 1 ≤ s.re) : twistFree d 18480 s := by
  intro ψ
  obtain ⟨h8, hcop⟩ := residue_class hd
  have hne : quadTwist ψ d ≠ 1 := quadTwist_ne_one ψ d (by omega) hcop
  rw [entireL, if_neg hne]
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl hne) hs

/-- So `RealTwistFree` is a statement about the interval `(1/2, 1)` only. -/
lemma realTwistFree_iff : RealTwistFree ↔
    ∀ (d : ℕ) [Fact d.Prime], d % 18480 = 9239 → ∀ x : ℝ, 1/2 < x → x < 1 →
      twistFree d 18480 x := by
  refine ⟨fun h d _ hd x hx _ => h d hd x hx, fun h d _ hd x hx => ?_⟩
  rcases lt_or_ge x 1 with hx1 | hx1
  · exact h d hd x hx hx1
  · exact twistFree_of_one_le hd (by simpa using hx1)

end Samples
end AegisOmega.SampleGap

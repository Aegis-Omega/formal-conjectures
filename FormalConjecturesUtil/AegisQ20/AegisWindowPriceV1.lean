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

public import FormalConjecturesUtil.AegisQ20.AegisDensityV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! Two arithmetic scales. Keep the true loss of places outside the fourth
power. This is a separate quantitative estimate on the very same remainder. -/
namespace AegisOmega.Discrete.Lift
open New New.Data Filter Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

private lemma scaled {φ x L ε η : ℝ}
    (hp : 0 ≤ φ) (hx : 1 ≤ x) (he : 0 < ε) (ht : 0 < η)
    (hl : 0 ≤ L) (hu : L ≤ x^ε + 1) :
    45 * φ * x^η * L^4 * √x + (1 + x^η) ≤
      (720 * φ + 2) * x^((1:ℝ)/2 + 4*ε + η) := by
  have hx' := zero_lt_one.trans_le hx
  have hc : L ≤ 2 * x^ε := by linarith [one_le_rpow hx he.le]
  have hk : L^4 * x^η * √x ≤ 16*x^((1:ℝ)/2 + 4*ε + η) := by
    calc
      _ ≤ (2*x^ε)^4 * x^η * √x := by gcongr
      _ = _ := by
        rw [mul_pow,← rpow_mul_natCast hx'.le, sqrt_eq_rpow, mul_assoc,
          mul_assoc, ← Real.rpow_add hx', ← Real.rpow_add hx']
        congr 1
        · norm_num
        · congr 1; push_cast; ring
  have hu' := rpow_le_rpow_of_exponent_le hx (show η ≤ 1/2 + 4*ε + η by linarith)
  linarith only [hu', one_le_rpow hx ht.le, mul_le_mul_of_nonneg_left hk hp]

private lemma count_loss {A B m x Z L φ R U V : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (hx : 0 < x) (hp : 0 ≤ φ) (hr : A ≤ B*Z) (hm : √x ≤ m)
    (hU : x*U ≤ 1) (hV : -(x*V) ≤ 1)
    (h : m * (B*(R-U) + A*V) ≤ 45*(A*φ*L^4)) :
    x*R ≤ 45*φ*Z*L^4*√x + (1+Z) := by
  have hm' := (sqrt_pos.mpr hx).trans_le hm
  have hk : x ≤ m*√x := by
    simpa [mul_self_sqrt hx.le] using mul_le_mul_of_nonneg_right hm (sqrt_nonneg x)
  have hz : 0 ≤ Z := by
    by_contra! hneg
    exact (not_lt.mpr (ha.trans hr)) (mul_neg_of_pos_of_neg hb hneg)
  have hcost : 45*(A*φ*L^4)*x ≤ 45*(B*Z*φ*L^4)*(m*√x) := by gcongr
  apply le_of_mul_le_mul_left _ (mul_pos hm' hb)
  linarith only [mul_le_mul_of_nonneg_right h hx.le, hcost,
    mul_le_mul_of_nonneg_left hU (mul_pos hm' hb).le,
    mul_le_mul_of_nonneg_left hV (mul_nonneg hm'.le ha), mul_le_mul_of_nonneg_left hr hm'.le]

/-- Explicit witnesses at the prescribed large scale ε, with no assumption about signs at
individual places. The ratio of the two place counts is controlled at scale η. -/
def PricedData (P : Parameters) (ε η : ℝ) (x : ℕ) : Prop :=
  ∃ D : Data P, D.natX = x ∧ (x : ℝ) ^ (ε/6) - 1 ≤ D.logX₁ ∧
    D.logB ∈ Set.Icc ((x : ℝ)^ε) ((x : ℝ)^ε + 1) ∧
    (#D.aPlaces : ℝ) ≤ #D.bPlaces * (x : ℝ)^η ∧
    D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB) ∧
    (x : ℝ) * primeRemainder P.d P.q₀ x ≤
      (720 * (P.q₀.totient : ℝ) + 2) * (x : ℝ)^((1:ℝ)/2 + 4*ε + η)

theorem price_at_fixed_scale (P : Parameters) {η ε : ℝ}
    (hη : 0 < η) (hle : η ≤ ε) (hlt : ε < 1/100)
    (balance : ∀ D : Data P, D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB)) :
    ∀ᶠ x : ℕ in atTop, PricedData P ε η x := by
  have hε := hη.trans_le hle
  have hq : P.q₀.Coprime P.d :=
    Nat.Coprime.of_dvd_left (P.q₀.dvd_mul_right _) (P.coprime_q₁_d 0)
  have hd : P.d ≠ 2 := by
    intro h
    have hw := Nat.Coprime.of_dvd_left P.two_dvd_q₀ hq
    rw [h] at hw
    norm_num at hw
  filter_upwards [two_scales P hη hle hlt, eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (secondary hd hq hε)] with x hex hx hsec
  obtain ⟨D, hxD, hy, hL, hr⟩ := hex
  have h := balance D
  refine ⟨D,hxD,hy,hL,hr,h,?_⟩
  have hx' : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have hdx : D.x = (x : ℝ) := D.exp_logX.trans (congrArg Nat.cast hxD)
  have ha : (0:ℝ) < D.a := HasLogBound.pos D
  have hm : √(x:ℝ) ≤ D.m := by rw [← hdx]; exact sqrt_le_iff.mpr ⟨by positivity, D.m_sq_mem_Icc.1⟩
  have hA : (0:ℝ) < #D.aPlaces := by rw [D.card_aPlaces,towerDeg]; positivity
  have hB := pos_of_mul_pos_left (hA.trans_le hr) (by positivity)
  have hh := hsec D.logX₁ hy
  have hs : (D.m:ℝ) * (#D.bPlaces*(primeRemainder P.d P.q₀ x -
      primeRemainder P.d P.q₀ (exp D.logX₁)) +
      #D.aPlaces * primeRemainder P.d 1 (exp D.logX₁)) ≤
      45*(#D.aPlaces*(P.q₀.totient:ℝ)*D.logB^4) := by
    apply le_of_mul_le_mul_left _ ha
    rw [D.totalRemainder_eq,errorUnit,D.f_eq_card_aPlaces_mul,Nat.cast_mul,hdx] at h
    unfold x₁ at h
    exact (le_of_eq (by ring)).trans (h.trans (le_of_eq (by ring)))
  exact (count_loss hA.le hB (zero_lt_one.trans_le hx') (Nat.cast_nonneg _) hr hm
    hh.1 hh.2 hs).trans (scaled (by positivity) hx' hε hη (HasLogBound.pos D).le hL.2)

#print axioms price_at_fixed_scale
end
end AegisOmega.Discrete.Lift

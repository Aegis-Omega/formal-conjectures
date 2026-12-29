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
AEGIS (ZL lane), Mathlib only, no grh-lean import. Module port of
research/rh/aegis_math/evidence/zl01/AegisGqRealV1.lean (ZL-10): header and imports only.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisGqSeriesV1

@[expose] public section

/-!
# ZL-10: `G_q(1)` is real (AEGIS-independent)

For real `x > 1` the L-series of the real coefficients `λ` is real (ZL-08a), so
`G_q(x) = L(λ, x) - x / (φ(q) (x - 1))` is real. `G_q` is analytic, hence continuous,
at `1` (ZL-07); the limit `x → 1⁺` gives `Im G_q(1) = 0`. This discharges hypothesis
`hreal` of ZL-09 over AEGIS's own definitions, without importing grh-lean.
-/

namespace AegisOmega.GqAnalytic
open Complex Filter Topology

variable {q : ℕ} [NeZero q] (d : ℕ) [Fact d.Prime]

/-- An L-series with real coefficients is real at a real point. -/
lemma LSeries_ofReal_im (f : ℕ → ℝ) (x : ℝ) :
    (LSeries (fun n => (f n : ℂ)) (x : ℂ)).im = 0 := by
  have h : ∀ n, LSeries.term (fun n => (f n : ℂ)) (x : ℂ) n =
      ((if n = 0 then 0 else f n / (n : ℝ) ^ x : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, if_neg hn, ofReal_div,
        ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
  rw [LSeries, funext h, ← ofReal_tsum, ofReal_im]

/-- `G_q` is real on the real half-line `x > 1`. -/
lemma Gq_ofReal_im (hd2 : d ≠ 2) (hcop : q.Coprime d) {x : ℝ} (hx : 1 < x) :
    (Gq d q (x : ℂ)).im = 0 := by
  have hs : 1 < (x : ℂ).re := by simpa using hx
  have hL := LSeries_lamK (q := q) d hd2 hcop hs
  have hG : Gq d q (x : ℂ) = LSeries (fun n => (lamK d q n : ℂ)) (x : ℂ) -
      ((x / ((Nat.totient q : ℝ) * (x - 1)) : ℝ) : ℂ) := by
    rw [hL]; push_cast; ring
  rw [hG, sub_im, LSeries_ofReal_im, ofReal_im, sub_zero]

/-- **ZL-10.** `Im G_q(1) = 0`: hypothesis `hreal` of ZL-09, proved over AEGIS definitions. -/
theorem Gq_one_im (hd2 : d ≠ 2) (hcop : q.Coprime d) : (Gq d q 1).im = 0 := by
  have hc : ContinuousAt (Gq d q) ((1 : ℝ) : ℂ) := by
    simpa using (analyticAt_Gq d q (s := 1) (by simp)).continuousAt
  have ht : Tendsto (fun x : ℝ => (Gq d q (x : ℂ)).im) (𝓝[>] 1) (𝓝 (Gq d q 1).im) := by
    have := ((continuous_im.tendsto _).comp
      (hc.tendsto.comp (continuous_ofReal.tendsto 1))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    simpa [Function.comp_def] using this
  have h0 : Tendsto (fun x : ℝ => (Gq d q (x : ℂ)).im) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun x hx => (Gq_ofReal_im d hd2 hcop hx).symm)
  exact tendsto_nhds_unique ht h0

end AegisOmega.GqAnalytic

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
import CvSSharpMomentWindowV1
import CvSTracePremisesL138V1
import CvSTraceKappaL138V1
import CvSTauFarL138ShortV1

/-!
# Probe: the window `2r ≤ 13/8` with the trace side discharged

`window_of_certificate_gram2_moment` (Codex `CvSSharpMomentWindowV1`, statement identical to the pin's
`CvSActualMomentWindowJoin2V1`) with `M = 5`, `L = 327/200`, `LT = 13/8`, `m = 11/10`,
no `H` terms, the boundary terms `dC`, `jB` (`k = 4`), the slack step function and trace bound of
`trace_premises_L138` (`T = 21/50`), the 719 atoms centred at `−359, …, 359`, `R = 360`,
`NP = 1500` and `|τ| ≤ 19` beyond (`tau_abs_le_after_1500`).

The Gram premises `hfin` and `hlow` (with `lam`, `Brow`, `ε`) remain hypotheses here.
This is not a closed window and not RH.
-/

open MeasureTheory FourierTransform Complex Set Filter
open scoped ComplexConjugate

noncomputable section

namespace AEGIS.CvSWindowL138ProbeV1

open AEGIS.CvSSharpMomentWindowV1 AEGIS.CvSMomentTraceV1 AEGIS.CvSMomentBasisV1
open AEGIS.CvSTraceDistK360V1 AEGIS.CvSTraceCellL138V1 AEGIS.CvSTraceV1 AEGIS.CvSTraceCramerV1
open AEGIS.CvSTraceIntegralL138V1 AEGIS.CvSTracePremisesL138V1
open AEGIS.CvSFeshbachWindowV1 AEGIS.CvSWindowCertV1 AEGIS.CvSLowBlockDecayV1
open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSGramTail2V1 AEGIS.CvSRingBridgeV1
open AEGIS.WeilCriticalLineKreinFormV1 AEGIS.RHDyadicDiagonalV13
open AEGIS.RHKreinZetaBridgeV1 AEGIS.RHKreinZetaBridgeV3
open AEGIS.CvSCrossCertV1 AEGIS.CvSGramTailV1 AEGIS.CvSRowTailV1 AEGIS.CvSCrossBoundV1

/-- The 719 centres `−359, …, 359`. -/
def center (i : Fin 719) : ℤ := (i.val : ℤ) - 359

/-- The 721-function trace family at `LT = 13/8` is a `TraceFamily`. -/
theorem augment_family_L138 :
    TraceFamily (13 / 8) (augment (fun i : Fin 719 => momentAtom (13 / 8) (center i))) where
  atom i x := by simp only [augment, Fin.append_left, center]
  mom s x := by
    fin_cases s
    · simp only [augment, Fin.append_right, momentFunction, sig]
      norm_num
      ring_nf
    · simp only [augment, Fin.append_right, momentFunction, sig]
      norm_num
      ring_nf

theorem augment_cont_L138 :
    ∀ i, Continuous (augment (fun i : Fin 719 => momentAtom (13 / 8) (center i)) i) :=
  augment_continuous fun _ => (basisFun_contDiff _ _ _).continuous

/-- `13/8 < log 6`. -/
theorem lt_log_six : (13 / 8 : ℝ) < Real.log ((5 + 1 : ℕ) : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  have h13 : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
  have h8 : Real.exp (13 / 8) ^ 8 < (6 : ℝ) ^ 8 := by
    rw [← Real.exp_nat_mul]
    have e : ((8 : ℕ) : ℝ) * (13 / 8) = 13 := by norm_num
    rw [e, h13]
    calc Real.exp 1 ^ 13 < (2.7182818286 : ℝ) ^ 13 :=
          pow_lt_pow_left₀ h (Real.exp_pos 1).le (by norm_num)
      _ < 6 ^ 8 := by norm_num
  push_cast
  norm_num
  exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) h8

theorem center_bound (i : Fin 719) : |center i| + 1 ≤ ((360 : ℕ) : ℤ) := by
  have h := i.isLt
  have : |center i| ≤ 359 := abs_le.mpr ⟨by simp only [center]; omega, by simp only [center]; omega⟩
  push_cast
  omega

/-- The 13/8 window, given the Gram premises. -/
theorem window_L138_of_gram
    {ε : ℝ} (hε : 0 < ε) (lam : (Fin 719 → ℂ) → Fin 719 → ℂ) (Brow : (Fin 719 → ℂ) → ℝ)
    (hfin : ∀ c, (∑ a ∈ Finset.Icc (-((1500 : ℕ) : ℤ)) (1500 : ℕ),
      ‖crossRow 5 (13 / 8) (lowFreq fun i => sinSqSupport (center i))
          (lowCoeff (13 / 8) (fun i => sinSqSupport (center i))
            (fun i => sinSqWeight (center i)) c) a -
        ∑ i, lam c i * atomRow (13 / 8) (fun i => sinSqSupport (center i))
          (fun i => sinSqWeight (center i)) i a‖ ^ 2) +
      gramTail2 5 (13 / 8) (lowFreq fun i => sinSqSupport (center i))
        (lowCoeff (13 / 8) (fun i => sinSqSupport (center i))
          (fun i => sinSqWeight (center i)) c) 19 ε 1500 ≤ Brow c)
    (hlow : ∀ c, Brow c / (2 * Real.pi * (13 / 8)) / (11 / 10 - (21 / 50) / (2 * Real.pi)) ≤
      2 * Real.pi *
      (∑ a ∈ lowFreq (fun i => sinSqSupport (center i)),
        ∑ b ∈ lowFreq (fun i => sinSqSupport (center i)),
        lowCoeff (13 / 8) (fun i => sinSqSupport (center i)) (fun i => sinSqWeight (center i)) c a *
          conj (lowCoeff (13 / 8) (fun i => sinSqSupport (center i))
            (fun i => sinSqWeight (center i)) c b) * (cvsEntry 5 (13 / 8) a b : ℂ)).re)
    (g : WeilCompactSmoothGV1) (hm : WeilMomentConditionsV1 g) (r a : ℝ)
    (hw : HalfWidthAt g r a) (h2r : 2 * r ≤ 13 / 8) :
    0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2,
        WeilZeroIndexSummandV1 (WeilAutocorrelationV1 g) rho).re := by
  obtain ⟨hsm, hsB, hs0, hc, hR, hT⟩ := trace_premises_L138 augment_family_L138 augment_cont_L138
  refine window_of_certificate_gram2_moment 5 (327 / 200) (13 / 8) (11 / 10) (by norm_num)
    (by norm_num) lt_log_six _ hsm _ hsB hs0 (n := 0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    AEGIS.CvSNoSlackCoreL138V1.dC AEGIS.CvSNoSlackCoreL138V1.jB (fun t => ?_) center (cfC h138)
    hR hT (AEGIS.CvSTraceKappaL138V1.gap_pos le_rfl) 360 1500 center_bound (by norm_num)
    (fun x hx => AEGIS.CvSTauFarL138ShortV1.tau_abs_le_after_1500 le_rfl hx) hε lam Brow hfin hlow
    g hm r a hw h2r
  simpa [AEGIS.CvSNoSlackCoreL138V1.B] using hc t

end AEGIS.CvSWindowL138ProbeV1

#print axioms AEGIS.CvSWindowL138ProbeV1.augment_family_L138
#print axioms AEGIS.CvSWindowL138ProbeV1.augment_cont_L138
#print axioms AEGIS.CvSWindowL138ProbeV1.lt_log_six
#print axioms AEGIS.CvSWindowL138ProbeV1.window_L138_of_gram

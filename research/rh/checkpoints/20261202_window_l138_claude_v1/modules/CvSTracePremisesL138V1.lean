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
import CvSTraceIntegralL138V1
import CvSTraceSumL138V1
import CvSHcertL138V1

/-!
# The trace premises of the 13/8 window from `hcert` and `sum_le`

The slack of `CvSHcertL138V1.hcert` is `sTab Lall` over all 2981 low-band cells. Its zero-slack cells contribute `0`, so it
equals the step function `sFun` of the 1931 active cells (`CvSTraceSumL138V1.Lall`, re-checked by `cellOk`), and
`CvSTraceIntegralL138V1.integral_mul_le` with `sum_le` bounds the trace integral by `21/50` for every trace family.
Not RH.
-/

open MeasureTheory Set

noncomputable section

namespace AEGIS.CvSTracePremisesL138V1

open AEGIS.CvSTraceCellL138V1 AEGIS.CvSTraceDistK360V1 AEGIS.CvSTraceV1 AEGIS.CvSTraceIntegralL138V1
open AEGIS.CvSTraceTDSoundProbeL138V1 (mkCell K0 const_ok)
open AEGIS.RHKreinZetaBridgeV1 AEGIS.RHKreinZetaBridgeV3

local notation "LS" => AEGIS.CvSTraceSumL138V1.Lall
local notation "LH" => AEGIS.CvSHcertL138V1.Lall
local notation "cA" => AEGIS.CvSTraceSumCoreL138V1.cA
local notation "cB'" => AEGIS.CvSTraceSumCoreL138V1.cB'
local notation "cS" => AEGIS.CvSTraceSumCoreL138V1.cS

/-- An active table cell as a checked `Cell` carrying its slack. -/
def toCell (x : ℕ × ℕ × ℕ) : Cell := { mkCell (cA x) (cB' x) with s := cS x }

def Lact : List Cell := List.map toCell LS

theorem cellOk_with {m : ℚ} {c : Cell} {s : ℚ} (hs : 0 ≤ s) (h : cellOk m c = true) :
    cellOk m { c with s := s } = true := by
  simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, hs⟩

theorem cS_nonneg (x : ℕ × ℕ × ℕ) : (0 : ℚ) ≤ cS x := by
  simp only [AEGIS.CvSTraceSumCoreL138V1.cS]; positivity

theorem lact_ok : ∀ c ∈ Lact, cellOk (11 / 10) c = true := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (by simpa only [Lact] using hc)
  have h := AEGIS.CvSTraceSumL138V1.all_ok
  simp only [AEGIS.CvSTraceSumCoreL138V1.allOk, List.all_eq_true] at h
  exact cellOk_with (cS_nonneg x) (h x hx)

theorem total_map : ∀ L : List (ℕ × ℕ × ℕ), total K0 (L.map toCell) = AEGIS.CvSTraceSumCoreL138V1.sumT L
  | [] => by simp [total, AEGIS.CvSTraceSumCoreL138V1.sumT]
  | x :: L => by
    have ih := total_map L
    simp only [AEGIS.CvSTraceSumCoreL138V1.sumT, List.foldr_cons, List.map_cons, total] at ih ⊢
    rw [ih]
    have e : 2 * ((toCell x).b - (toCell x).a) * (toCell x).s * (toCell x).TD K0 =
        2 * (cB' x - cA x) * cS x * (mkCell (cA x) (cB' x)).TD K0 := rfl
    rw [e]; ring

theorem total_le : total K0 Lact ≤ 21 / 50 := by
  rw [Lact, total_map]; exact AEGIS.CvSTraceSumL138V1.sum_le

/-- The active list is the positive-slack part of the `hcert` list. -/
theorem ls_eq : LS = List.filter (fun x => decide (0 < x.2.2)) LH := by decide +kernel

theorem sFun_map (t : ℝ) : ∀ L : List (ℕ × ℕ × ℕ),
    sFun (L.map toCell) t = AEGIS.CvSHcertCoreL138V1.sTab L t
  | [] => by simp [sFun, AEGIS.CvSHcertCoreL138V1.sTab]
  | x :: L => by
    have ih := sFun_map t L
    simp only [List.map_cons, sFun, AEGIS.CvSHcertCoreL138V1.sTab, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    by_cases h : ((AEGIS.CvSHcertCoreL138V1.cA x : ℚ) : ℝ) ≤ |t| ∧ |t| < ((AEGIS.CvSHcertCoreL138V1.cB' x : ℚ) : ℝ)
    · rw [Set.indicator_of_mem (show t ∈ cellSet (toCell x) from h), if_pos h]; rfl
    · rw [Set.indicator_of_notMem (show t ∉ cellSet (toCell x) from h), if_neg h]

theorem sTab_filter (t : ℝ) : ∀ L : List (ℕ × ℕ × ℕ),
    AEGIS.CvSHcertCoreL138V1.sTab (L.filter (fun x => decide (0 < x.2.2))) t = AEGIS.CvSHcertCoreL138V1.sTab L t
  | [] => rfl
  | x :: L => by
    have ih := sTab_filter t L
    by_cases hx : 0 < x.2.2
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      simp only [AEGIS.CvSHcertCoreL138V1.sTab, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
    · rw [List.filter_cons_of_neg (by simpa using hx)]
      have h0 : x.2.2 = 0 := by omega
      simp only [AEGIS.CvSHcertCoreL138V1.sTab, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      simp [AEGIS.CvSHcertCoreL138V1.cS, h0]

theorem sTab_eq_sFun : AEGIS.CvSHcertCoreL138V1.sTab LH = sFun Lact := by
  funext t
  rw [Lact, sFun_map, ls_eq, sTab_filter]

/-- **The trace premises at 13/8** for every 721-member trace family, with the slack of `hcert`. -/
theorem trace_premises_L138 {V : Fin 721 → ℝ → ℂ} (hV : TraceFamily (13 / 8) V) (hVc : ∀ i, Continuous (V i)) :
    Measurable (AEGIS.CvSHcertCoreL138V1.sTab LH) ∧
      (∀ t, |AEGIS.CvSHcertCoreL138V1.sTab LH t| ≤ (sMax Lact : ℝ)) ∧
      (∀ t, 0 ≤ AEGIS.CvSHcertCoreL138V1.sTab LH t) ∧
      (∀ t : ℝ, 0 ≤ Wt t * (ScertM 5 t - 11 / 10) + AEGIS.CvSNoSlackCoreL138V1.B t +
        Wt t * AEGIS.CvSHcertCoreL138V1.sTab LH t) ∧
      Integrable (fun t => AEGIS.CvSHcertCoreL138V1.sTab LH t * trialDist 0 (13 / 8) V (cfC h138) t) ∧
      (∫ t, AEGIS.CvSHcertCoreL138V1.sTab LH t * trialDist 0 (13 / 8) V (cfC h138) t) ≤ 21 / 50 := by
  rw [sTab_eq_sFun]
  have hk := const_ok
  have h := lact_ok
  refine ⟨sFun_measurable _, fun t => ?_, sFun_nonneg h, fun t => ?_, integrable_mul hk hV hVc h, ?_⟩
  · rw [abs_of_nonneg (sFun_nonneg h t)]; exact sFun_le h t
  · rw [← sTab_eq_sFun]; exact AEGIS.CvSHcertL138V1.hcert t
  · refine (integral_mul_le hk hV hVc h).trans ?_
    have := (Rat.cast_le (K := ℝ)).mpr total_le
    push_cast at this; exact this

end AEGIS.CvSTracePremisesL138V1

#print axioms AEGIS.CvSTracePremisesL138V1.ls_eq
#print axioms AEGIS.CvSTracePremisesL138V1.sTab_eq_sFun
#print axioms AEGIS.CvSTracePremisesL138V1.trace_premises_L138

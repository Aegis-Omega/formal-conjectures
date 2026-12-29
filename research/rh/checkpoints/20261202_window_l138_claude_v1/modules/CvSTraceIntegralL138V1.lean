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

import CvSTraceCellL138V1

/-!
# From checked cells to the slack function and the trace integral at L = 13/8

For a list of cells that pass `cellOk`, the step function
`sFun cs t = Σ_c s_c · 𝟙[a_c ≤ |t| < b_c]` is measurable, bounded and nonnegative, and

* `integrable_mul`, `integral_mul_le`: `t ↦ sFun cs t · trialDist(t)` is integrable with
  integral at most `total k cs = Σ_c 2 (b_c − a_c) s_c TD_c`;
(The worst-case slack lemma of the 11/8 module is not ported: at 13/8 the slack is certified by
`CvSHcertL138V1.hcert`.)

Not RH.
-/

open MeasureTheory Set

noncomputable section

namespace AEGIS.CvSTraceIntegralL138V1

open AEGIS.CvSTraceCellL138V1 AEGIS.CvSTraceDistK360V1 AEGIS.CvSTraceV1 AEGIS.CvSTauPrimeL12V1
open AEGIS.CvSDiagL12V1 AEGIS.CvSHplusBoundsV1 AEGIS.RHKreinZetaBridgeV1 AEGIS.RHKreinZetaBridgeV3
open AEGIS.CvSTauL12V1

def cellSet (c : Cell) : Set ℝ := {t | (c.a : ℝ) ≤ |t| ∧ |t| < c.b}

def sFun : List Cell → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (cellSet c).indicator (fun _ => (c.s : ℝ)) t + sFun cs t

def bnd (k : Consts) : List Cell → ℝ → ℝ
  | [], _ => 0
  | c :: cs, t => (cellSet c).indicator (fun _ => (c.s : ℝ) * c.TD k) t + bnd k cs t

def total (k : Consts) : List Cell → ℚ
  | [] => 0
  | c :: cs => 2 * (c.b - c.a) * c.s * c.TD k + total k cs

def sMax : List Cell → ℚ
  | [] => 0
  | c :: cs => c.s + sMax cs

theorem cellSet_measurable (c : Cell) : MeasurableSet (cellSet c) :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)

theorem cellSet_sub (c : Cell) :
    cellSet c ⊆ Icc (c.a : ℝ) c.b ∪ Icc (-(c.b : ℝ)) (-(c.a : ℝ)) := by
  intro t ⟨h1, h2⟩
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at h1 h2
    exact Or.inl ⟨h1, h2.le⟩
  · rw [abs_of_nonpos h] at h1 h2
    exact Or.inr ⟨by linarith, by linarith⟩

theorem volume_cellSet_lt (c : Cell) : volume (cellSet c) < ⊤ :=
  (measure_mono (cellSet_sub c)).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩))

theorem volume_cellSet_le (c : Cell) (hab : (c.a : ℝ) ≤ c.b) :
    (volume (cellSet c)).toReal ≤ 2 * ((c.b : ℝ) - c.a) := by
  have h1 : volume (cellSet c) ≤ ENNReal.ofReal ((c.b : ℝ) - c.a) + ENNReal.ofReal ((c.b : ℝ) - c.a) := by
    refine (measure_mono (cellSet_sub c)).trans ((measure_union_le _ _).trans ?_)
    rw [Real.volume_Icc, Real.volume_Icc, show -(c.a : ℝ) - -(c.b : ℝ) = c.b - c.a by ring]
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)] at h2
  linarith

theorem integrable_ind (c : Cell) (C : ℝ) : Integrable ((cellSet c).indicator fun _ => C) :=
  (integrable_indicator_iff (cellSet_measurable c)).2
    (integrableOn_const (volume_cellSet_lt c).ne)

theorem integral_ind_le (c : Cell) {C : ℝ} (hC : 0 ≤ C) (hab : (c.a : ℝ) ≤ c.b) :
    ∫ t, (cellSet c).indicator (fun _ => C) t ≤ 2 * ((c.b : ℝ) - c.a) * C := by
  rw [integral_indicator_const C (cellSet_measurable c), smul_eq_mul]
  have := volume_cellSet_le c hab
  simp only [measureReal_def]
  nlinarith

theorem sFun_measurable : ∀ cs : List Cell, Measurable (sFun cs)
  | [] => measurable_const
  | c :: cs => (measurable_const.indicator (cellSet_measurable c)).add (sFun_measurable cs)

variable {m : ℚ} {k : Consts}

theorem sFun_nonneg : ∀ {cs : List Cell}, (∀ c ∈ cs, cellOk m c = true) → ∀ t, 0 ≤ sFun cs t
  | [], _, _ => le_rfl
  | c :: cs, h, t => by
    have hs : (0 : ℝ) ≤ c.s := by exact_mod_cast (cellOk_facts (h c (by simp))).2.2.2.2.2.2.2.2.2.2.2.2
    have := sFun_nonneg (cs := cs) (fun c hc => h c (by simp [hc])) t
    simp only [sFun]
    exact add_nonneg (indicator_nonneg (fun _ _ => hs) _) this

theorem sFun_le : ∀ {cs : List Cell}, (∀ c ∈ cs, cellOk m c = true) → ∀ t, sFun cs t ≤ sMax cs
  | [], _, _ => by simp [sFun, sMax]
  | c :: cs, h, t => by
    have hs : (0 : ℝ) ≤ c.s := by exact_mod_cast (cellOk_facts (h c (by simp))).2.2.2.2.2.2.2.2.2.2.2.2
    have := sFun_le (cs := cs) (fun c hc => h c (by simp [hc])) t
    simp only [sFun, sMax, Rat.cast_add]
    have hi : (cellSet c).indicator (fun _ => (c.s : ℝ)) t ≤ c.s :=
      indicator_le_self' (fun _ _ => hs) t
    linarith

theorem sFun_ge : ∀ {cs : List Cell}, (∀ c ∈ cs, cellOk m c = true) → ∀ {c : Cell}, c ∈ cs →
    ∀ {t : ℝ}, t ∈ cellSet c → (c.s : ℝ) ≤ sFun cs t
  | [], _, _, hc, _, _ => by simp at hc
  | c' :: cs, h, c, hc, t, ht => by
    have hrest := sFun_nonneg (cs := cs) (fun c hc => h c (by simp [hc])) t
    have hs' : (0 : ℝ) ≤ c'.s := by exact_mod_cast (cellOk_facts (h c' (by simp))).2.2.2.2.2.2.2.2.2.2.2.2
    simp only [sFun]
    rcases List.mem_cons.mp hc with e | hc'
    · subst e
      rw [indicator_of_mem ht]
      linarith
    · have := sFun_ge (cs := cs) (fun c hc => h c (by simp [hc])) hc' ht
      have := indicator_nonneg (s := cellSet c') (fun _ _ => hs') t
      linarith

/-! ### The trace integral -/

theorem TD_nonneg {c : Cell} (hk : constOk k = true) (hc : cellOk m c = true)
    {V : Fin 721 → ℝ → ℂ} (hV : TraceFamily (13 / 8) V) (hVc : ∀ i, Continuous (V i)) :
    (0 : ℝ) ≤ c.TD k := by
  obtain ⟨ha, hab, -⟩ := cellOk_facts hc
  have ha' : (0 : ℝ) ≤ c.a := by exact_mod_cast ha
  have hab' : (c.a : ℝ) ≤ c.b := by exact_mod_cast hab.le
  have h := (cell_sound hk hc hV hVc (t := c.a) (by rw [abs_of_nonneg ha']) (by rwa [abs_of_nonneg ha']))
  refine le_trans ?_ h
  exact integral_nonneg fun _ => sq_nonneg _

theorem trialDist_nonneg (V : Fin 721 → ℝ → ℂ) (t : ℝ) : 0 ≤ trialDist 0 (13 / 8) V (cfC h138) t :=
  integral_nonneg fun _ => sq_nonneg _

theorem mul_le_bnd (hk : constOk k = true) {V : Fin 721 → ℝ → ℂ} (hV : TraceFamily (13 / 8) V)
    (hVc : ∀ i, Continuous (V i)) :
    ∀ {cs : List Cell}, (∀ c ∈ cs, cellOk m c = true) → ∀ t,
      sFun cs t * trialDist 0 (13 / 8) V (cfC h138) t ≤ bnd k cs t
  | [], _, t => by simp [sFun, bnd]
  | c :: cs, h, t => by
    have hrest := mul_le_bnd hk hV hVc (cs := cs) (fun c hc => h c (by simp [hc])) t
    have hc := h c (by simp)
    have hs : (0 : ℝ) ≤ c.s := by exact_mod_cast (cellOk_facts hc).2.2.2.2.2.2.2.2.2.2.2.2
    simp only [sFun, bnd, add_mul]
    refine add_le_add ?_ hrest
    by_cases ht : t ∈ cellSet c
    · rw [indicator_of_mem ht, indicator_of_mem ht]
      exact mul_le_mul_of_nonneg_left (cell_sound hk hc hV hVc ht.1 ht.2.le) hs
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]

theorem bnd_integrable : ∀ cs : List Cell, Integrable (bnd k cs)
  | [] => integrable_zero _ _ _
  | c :: cs => (integrable_ind c _).add (bnd_integrable cs)

theorem integral_bnd_le (hk : constOk k = true) {V : Fin 721 → ℝ → ℂ} (hV : TraceFamily (13 / 8) V)
    (hVc : ∀ i, Continuous (V i)) :
    ∀ {cs : List Cell}, (∀ c ∈ cs, cellOk m c = true) → ∫ t, bnd k cs t ≤ total k cs
  | [], _ => by simp [bnd, total]
  | c :: cs, h => by
    have hrest := integral_bnd_le hk hV hVc (cs := cs) (fun c hc => h c (by simp [hc]))
    have hc := h c (by simp)
    obtain ⟨-, hab, -⟩ := cellOk_facts hc
    have hs : (0 : ℝ) ≤ c.s := by exact_mod_cast (cellOk_facts hc).2.2.2.2.2.2.2.2.2.2.2.2
    have hTD := TD_nonneg hk hc hV hVc
    have hab' : (c.a : ℝ) ≤ c.b := by exact_mod_cast hab.le
    simp only [bnd, total]
    rw [integral_add (integrable_ind c _) (bnd_integrable cs)]
    have := integral_ind_le c (mul_nonneg hs hTD) hab'
    push_cast
    nlinarith

theorem integrable_mul (hk : constOk k = true) {V : Fin 721 → ℝ → ℂ} (hV : TraceFamily (13 / 8) V)
    (hVc : ∀ i, Continuous (V i)) {cs : List Cell} (h : ∀ c ∈ cs, cellOk m c = true) :
    Integrable fun t => sFun cs t * trialDist 0 (13 / 8) V (cfC h138) t := by
  refine (bnd_integrable (k := k) cs).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact ((sFun_measurable cs).mul (trialDist_continuous h138 hVc).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sFun_nonneg h t) (trialDist_nonneg V t))]
    exact mul_le_bnd hk hV hVc h t

theorem integral_mul_le (hk : constOk k = true) {V : Fin 721 → ℝ → ℂ} (hV : TraceFamily (13 / 8) V)
    (hVc : ∀ i, Continuous (V i)) {cs : List Cell} (h : ∀ c ∈ cs, cellOk m c = true) :
    ∫ t, sFun cs t * trialDist 0 (13 / 8) V (cfC h138) t ≤ total k cs :=
  (integral_mono (integrable_mul hk hV hVc h) (bnd_integrable (k := k) cs) (mul_le_bnd hk hV hVc h)).trans
    (integral_bnd_le hk hV hVc h)

theorem total_append (l1 l2 : List Cell) : total k (l1 ++ l2) = total k l1 + total k l2 := by
  induction l1 with
  | nil => simp [total]
  | cons c cs ih => simp only [List.cons_append, total, ih]; ring

end AEGIS.CvSTraceIntegralL138V1

#print axioms AEGIS.CvSTraceIntegralL138V1.volume_cellSet_le
#print axioms AEGIS.CvSTraceIntegralL138V1.sFun_measurable
#print axioms AEGIS.CvSTraceIntegralL138V1.integrable_mul
#print axioms AEGIS.CvSTraceIntegralL138V1.integral_mul_le

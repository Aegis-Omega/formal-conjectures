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
import CvSLowBandCellL138V1
import CvSNoSlackL138V1

/-!
# The 13/8 pointwise certificate `hcert` from the low-band cells and `no_slack`

Cells are natural triples `(a, b, s)`: `[a/2²⁰, b/2²⁰)` with slack `s/10²⁰`. `lowChainOk A L B` checks that the cells of
`L` are contiguous from `A` to `B` and pass `lowOk`; `sTab L t = Σ_{x ∈ L} s_x · 1{a_x ≤ |t| < b_x}`. Not RH.
-/

open MeasureTheory Set

namespace AEGIS.CvSHcertCoreL138V1

open AEGIS.CvSLowBandCellL138V1 AEGIS.CvSNoSlackCoreL138V1 AEGIS.CvSNoSlackL138V1
  AEGIS.RHKreinZetaBridgeV1 AEGIS.RHKreinZetaBridgeV3

def cA (x : ℕ × ℕ × ℕ) : ℚ := (x.1 : ℚ) / 2 ^ 20
def cB' (x : ℕ × ℕ × ℕ) : ℚ := (x.2.1 : ℚ) / 2 ^ 20
def cS (x : ℕ × ℕ × ℕ) : ℚ := (x.2.2 : ℚ) / 10 ^ 20

def lowChainOk : ℚ → List (ℕ × ℕ × ℕ) → ℚ → Bool
  | a, [], hi => decide (a = hi)
  | a, x :: rest, hi => decide (cA x = a) && lowOk (cA x) (cB' x) (cS x) && lowChainOk (cB' x) rest hi

theorem lowChainOk_append : ∀ {L : List (ℕ × ℕ × ℕ)} {a m hi : ℚ} {M : List (ℕ × ℕ × ℕ)},
    lowChainOk a L m = true → lowChainOk m M hi = true → lowChainOk a (L ++ M) hi = true
  | [], a, m, hi, M, h1, h2 => by
      simp only [lowChainOk, decide_eq_true_eq] at h1; subst h1; simpa using h2
  | x :: rest, a, m, hi, M, h1, h2 => by
      simp only [lowChainOk, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨h0, hx⟩, hr⟩ := h1
      simp only [List.cons_append, lowChainOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨h0, hx⟩, lowChainOk_append hr h2⟩

theorem lowChainOk_mem : ∀ {L : List (ℕ × ℕ × ℕ)} {a hi : ℚ}, lowChainOk a L hi = true →
    ∀ {τ : ℝ}, (a : ℝ) ≤ τ → τ < hi →
      ∃ x ∈ L, (cA x : ℝ) ≤ τ ∧ τ < cB' x ∧ lowOk (cA x) (cB' x) (cS x) = true
  | [], a, hi, h, τ, h1, h2 => by
      simp only [lowChainOk, decide_eq_true_eq] at h; subst h; exact absurd (h1.trans_lt h2) (lt_irrefl _)
  | x :: rest, a, hi, h, τ, h1, h2 => by
      simp only [lowChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h0, hx⟩, hr⟩ := h
      by_cases hb : τ < cB' x
      · exact ⟨x, List.mem_cons_self .., by rw [h0]; exact h1, hb, hx⟩
      · obtain ⟨y, hy, hy1, hy2, hy3⟩ := lowChainOk_mem hr (not_lt.mp hb) h2
        exact ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2, hy3⟩

theorem lowChainOk_nonneg : ∀ {L : List (ℕ × ℕ × ℕ)} {a hi : ℚ}, lowChainOk a L hi = true →
    ∀ x ∈ L, (0 : ℚ) ≤ cS x
  | [], _, _, _, x, hx => by simp at hx
  | y :: rest, a, hi, h, x, hx => by
      simp only [lowChainOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨-, hy⟩, hr⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hy; exact hy.1.1.1.2
      · exact lowChainOk_nonneg hr x hx

/-- The slack: `s_x` on the cell `a_x ≤ |t| < b_x`. -/
noncomputable def sTab (L : List (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
  (L.map fun x => if (cA x : ℝ) ≤ |t| ∧ |t| < cB' x then (cS x : ℝ) else 0).sum

theorem sTab_nonneg {L : List (ℕ × ℕ × ℕ)} (hL : ∀ x ∈ L, (0 : ℚ) ≤ cS x) (t : ℝ) : 0 ≤ sTab L t := by
  unfold sTab
  apply List.sum_nonneg
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  split_ifs
  · exact_mod_cast hL x hx
  · exact le_rfl

theorem sTab_ge {L : List (ℕ × ℕ × ℕ)} (hL : ∀ x ∈ L, (0 : ℚ) ≤ cS x) {x : ℕ × ℕ × ℕ} (hx : x ∈ L) {t : ℝ}
    (h1 : (cA x : ℝ) ≤ |t|) (h2 : |t| < cB' x) : (cS x : ℝ) ≤ sTab L t := by
  unfold sTab
  have hmem : (if (cA x : ℝ) ≤ |t| ∧ |t| < cB' x then (cS x : ℝ) else 0) ∈
      L.map fun x => if (cA x : ℝ) ≤ |t| ∧ |t| < cB' x then (cS x : ℝ) else 0 := List.mem_map_of_mem hx
  have := List.single_le_sum (fun y hy => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    split_ifs
    · exact_mod_cast hL z hz
    · exact le_rfl) _ hmem
  rwa [if_pos ⟨h1, h2⟩] at this

/-- **`hcert` at every `t`**, joined at `|t| = 1090` with `no_slack`. -/
theorem hcert_of_chain {L : List (ℕ × ℕ × ℕ)} (hL : lowChainOk 0 L 1090 = true) (t : ℝ) :
    0 ≤ Wt t * (ScertM 5 t - 11 / 10) + B t + Wt t * sTab L t := by
  have hn := lowChainOk_nonneg hL
  have hW : 0 ≤ Wt t := by unfold Wt; positivity
  have hs := sTab_nonneg hn t
  by_cases ht : |t| < 1090
  · obtain ⟨x, hx, h1, h2, hok⟩ := lowChainOk_mem hL (τ := |t|) (by simpa using abs_nonneg t) (by simpa using ht)
    have hc := low_sound hok (t := t) h1 h2.le
    have hge := sTab_ge hn hx h1 h2
    nlinarith [mul_le_mul_of_nonneg_left hge hW]
  · have := no_slack (t := t) (not_lt.mp ht)
    nlinarith [mul_nonneg hW hs]

end AEGIS.CvSHcertCoreL138V1

#print axioms AEGIS.CvSHcertCoreL138V1.hcert_of_chain

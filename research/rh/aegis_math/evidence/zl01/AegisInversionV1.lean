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

import AegisHexagramV1

/-!
# ZL-19: the hexagram inversion and the difference between a and −a mod 64

For counts `c` on the 32 odd classes mod 64 let `W c s = ∑_b walsh s b · c b` (ZL-17's Walsh
signs). Proved for arbitrary integer counts:

* reflection: for even masks `walsh s (64 − a) = (−1)^{|s|} walsh s a` (`walsh_neg`);
* exact inversion: `∑_{s even} walsh s a · W c s = 32 · c a` (`inversion`);
* difference: `∑_{s ∈ M} walsh s a · W c s = 16 (c a − c (64 − a))`, `M` = even masks of odd
  weight (`difference`). So `c a − c(−a)` is carried only by the 16 odd-weight masks;
* their lower-trigram part is exactly the two odd characters mod 8:
  `16 (c a − c(64−a)) = χ₄(a) W c 2 + χ₈'(a) W c 4 + ∑_{s ∈ M, s ≥ 8} …` (`difference_split`).

Instance: the operator's counts at `x = 9 999 999 976` (`classes.tsv`, taken as data, not as
verified prime counts): `C(31) − C(33) = 3641`, with band numerators lower 14898, upper 380,
mixed 42978 (`obs_gap`, `obs_bands`). These are identities about the data; GRH, the
Chebyshev-bias prediction and the prime counts themselves are not formalized. RH is not proved.
-/

namespace AegisOmega.Inversion
open AegisOmega.Hexagram

/-- Odd classes mod 64. -/
def oddSet : Finset ℕ := (Finset.range 64).filter (· % 2 = 1)

/-- Even masks. -/
def E : Finset ℕ := (Finset.range 64).filter (· % 2 = 0)

/-- Even masks of odd weight. -/
def M : Finset ℕ := (Finset.range 64).filter (fun s => s % 2 = 0 ∧ par s = 1)

/-- Walsh transform of counts on odd classes. -/
def W (c : ℕ → ℤ) (s : ℕ) : ℤ := ∑ b ∈ oddSet, walsh s b * c b

theorem walsh_neg : ∀ s ∈ E, ∀ a ∈ oddSet,
    walsh s (64 - a) = (if par s = 0 then 1 else -1) * walsh s a := by
  decide +kernel

lemma neg_mem : ∀ a ∈ oddSet, 64 - a ∈ oddSet := by decide

lemma ne_neg : ∀ a ∈ oddSet, 64 - a ≠ a := by decide

lemma orthoE : ∀ a ∈ oddSet, ∀ b ∈ oddSet,
    ∑ s ∈ E, walsh s a * walsh s b = 32 * (if a = b then 1 else 0) := by
  decide +kernel

lemma orthoM : ∀ a ∈ oddSet, ∀ b ∈ oddSet, ∑ s ∈ M, walsh s a * walsh s b =
    16 * (if a = b then 1 else 0) - 16 * (if 64 - a = b then 1 else 0) := by
  decide +kernel

lemma swap (T : Finset ℕ) (c : ℕ → ℤ) (a : ℕ) :
    ∑ s ∈ T, walsh s a * W c s = ∑ b ∈ oddSet, c b * ∑ s ∈ T, walsh s a * walsh s b := by
  unfold W
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s _ => by ring

theorem inversion (c : ℕ → ℤ) {a : ℕ} (ha : a ∈ oddSet) :
    ∑ s ∈ E, walsh s a * W c s = 32 * c a := by
  rw [swap, Finset.sum_congr rfl fun b hb => by rw [orthoE a ha b hb]]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos ha]; ring

theorem difference (c : ℕ → ℤ) {a : ℕ} (ha : a ∈ oddSet) :
    ∑ s ∈ M, walsh s a * W c s = 16 * (c a - c (64 - a)) := by
  rw [swap, Finset.sum_congr rfl fun b hb => by rw [orthoM a ha b hb]]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos ha, if_pos (neg_mem a ha)]; ring

lemma M_lower : M.filter (· < 8) = {2, 4} := by decide

theorem difference_split (c : ℕ → ℤ) {a : ℕ} (ha : a ∈ oddSet) :
    16 * (c a - c (64 - a)) = ZMod.χ₄ a * W c 2 + ZMod.χ₈' a * W c 4 +
      ∑ s ∈ M.filter (fun s => ¬ s < 8), walsh s a * W c s := by
  rw [← difference c ha, ← Finset.sum_filter_add_sum_filter_not M (· < 8), M_lower]
  have ha' : a < 64 ∧ a % 2 = 1 := by simpa [oddSet] using ha
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    walsh_two a ha'.1 ha'.2, walsh_four a ha'.1 ha'.2]

/-- The operator's counts on odd classes `2i+1` at `x = 9 999 999 976` (data). -/
def obsList : List ℤ := [14220216,14218970,14220624,14221491,14220669,14221568,14220720,14219580,14221800,14221176,14219951,14221301,14219112,14220372,14220104,14222145,14218504,14220825,14220711,14221598,14219934,14220341,14220768,14220289,14219753,14220501,14220814,14219019,14218771,14219274,14220824,14220785]

/-- Counts as a function of the class. -/
def obs (a : ℕ) : ℤ := obsList.getD (a / 2) 0

theorem obs_gap : obs 31 - obs 33 = 3641 := by decide

theorem obs_bands :
    ∑ s ∈ M.filter (· < 8), walsh s 31 * W obs s = 14898 ∧
    ∑ s ∈ M.filter (fun s => 8 ≤ s ∧ s % 8 = 0), walsh s 31 * W obs s = 380 ∧
    ∑ s ∈ M.filter (fun s => 8 ≤ s ∧ s % 8 ≠ 0), walsh s 31 * W obs s = 42978 := by
  decide +kernel

theorem obs_difference : ∑ s ∈ M, walsh s 31 * W obs s = 16 * 3641 := by
  rw [difference obs (by decide), show 64 - 31 = 33 from rfl, obs_gap]

end AegisOmega.Inversion

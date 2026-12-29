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
import CvSTauFast2L138LocalV1

/-!
# Probe: `τ_k` at `L = 13/8`, `k = 1 … 5`, for every prime cutoff `M ≥ 5`

Boxes from `CvSTauFast2L138LocalV1.tauF2` (second-order tail, `J = 2647`, `K = 20`), rounded outward to `2⁻⁴⁸`;
the prime part contains `ppw 4 · sin(π·16k·log 5/13)`. Each box is re-checked by `decide +kernel`. Not RH.
-/

namespace AEGIS.CvSTau2L138ProbeV1

open AEGIS.CvSTauFast2L138LocalV1 AEGIS.CvSRowTailV1

set_option maxRecDepth 100000 in
theorem tau_box_1 {M : ℕ} (hM : 5 ≤ M) :
    ((117957490300417/281474976710656 : ℚ) : ℝ) ≤ tau M (13 / 8) 1 ∧ tau M (13 / 8) 1 ≤ ((58978745150209/140737488355328 : ℚ) : ℝ) :=
  tauF2_sound hM (k := 1) (J := 2647) (K := 20) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tau_box_2 {M : ℕ} (hM : 5 ≤ M) :
    ((100798174624267/35184372088832 : ℚ) : ℝ) ≤ tau M (13 / 8) 2 ∧ tau M (13 / 8) 2 ≤ ((403192698497069/140737488355328 : ℚ) : ℝ) :=
  tauF2_sound hM (k := 2) (J := 2647) (K := 20) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tau_box_3 {M : ℕ} (hM : 5 ≤ M) :
    ((1954959231852323/281474976710656 : ℚ) : ℝ) ≤ tau M (13 / 8) 3 ∧ tau M (13 / 8) 3 ≤ ((488739807963081/70368744177664 : ℚ) : ℝ) :=
  tauF2_sound hM (k := 3) (J := 2647) (K := 20) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tau_box_4 {M : ℕ} (hM : 5 ≤ M) :
    ((-32996892117231/17592186044416 : ℚ) : ℝ) ≤ tau M (13 / 8) 4 ∧ tau M (13 / 8) 4 ≤ ((-527950273875695/281474976710656 : ℚ) : ℝ) :=
  tauF2_sound hM (k := 4) (J := 2647) (K := 20) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem tau_box_5 {M : ℕ} (hM : 5 ≤ M) :
    ((376342655220127/35184372088832 : ℚ) : ℝ) ≤ tau M (13 / 8) 5 ∧ tau M (13 / 8) 5 ≤ ((3010741241761017/281474976710656 : ℚ) : ℝ) :=
  tauF2_sound hM (k := 5) (J := 2647) (K := 20) (by decide +kernel)

end AEGIS.CvSTau2L138ProbeV1

#print axioms AEGIS.CvSTau2L138ProbeV1.tau_box_1
#print axioms AEGIS.CvSTau2L138ProbeV1.tau_box_2
#print axioms AEGIS.CvSTau2L138ProbeV1.tau_box_3
#print axioms AEGIS.CvSTau2L138ProbeV1.tau_box_4
#print axioms AEGIS.CvSTau2L138ProbeV1.tau_box_5

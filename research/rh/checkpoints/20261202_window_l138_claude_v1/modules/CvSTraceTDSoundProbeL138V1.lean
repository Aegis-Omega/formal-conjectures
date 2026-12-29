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
# Probe: `trialDist ≤ TD` on the active low-band cell `[536, 538]` (K = 360, clipped enclosures)

`CvSTraceCellL138V1.cell_sound` (the `CvSTraceCellL118V1` proof ported to `LT = 13/8`, 719 atoms, `Fin 721`) applied to
one cell: the kernel checks `constOk` and `cellOk` for proposed data, and the bound holds for every trace family `V`.
Not RH.
-/

namespace AEGIS.CvSTraceTDSoundProbeL138V1

open AEGIS.CvSTraceCellL138V1 AEGIS.CvSTraceDistK360V1 AEGIS.CvSTraceV1

def nsqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if (x + n / x) / 2 < x then nsqrtAux n f ((x + n / x) / 2) else x
def nsqrt (n : ℕ) : ℕ := nsqrtAux n 256 n
/-- `√q` from above at `2⁻⁶⁴` (only proposes data; `cellOk`/`constOk` re-check it). -/
def sqrtUp64 (q : ℚ) : ℚ := ((nsqrt (⌈q * 2 ^ 128⌉).toNat + 1 : ℕ) : ℚ) / 2 ^ 64

def K0 : Consts := ⟨sqrtUp64 tb0, sqrtUp64 tb1⟩

def mkCell (a b : ℚ) : Cell :=
  let c0 : Cell := ⟨a, b, 0, 1, 0, 0, 0⟩
  let al := sqrtUp64 c0.Aup
  let n0 := sqrtUp64 (c0.Pup nc0) / (a ^ 2 + 1 / 4)
  let n1 := sqrtUp64 (c0.Pup nc1) / (a ^ 2 + 1 / 4)
  let c1 : Cell := ⟨a, b, 0, 1, al, n0, n1⟩
  let B := c1.G2 K0 * (tb0 + tb1)
  ⟨a, b, 0, sqrtUp64 (B / max c1.Aup (1 / 2 ^ 200)) + 1 / 2 ^ 20, al, n0, n1⟩

theorem const_ok : constOk K0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cell_ok : cellOk (11 / 10) (mkCell 536 538) = true := by decide +kernel

/-- **`trialDist ≤ TD` on `536 ≤ |t| ≤ 538`** for every 721-member trace family. -/
theorem trialDist_le_cell {V : Fin 721 → ℝ → ℂ} (hV : TraceFamily (13 / 8) V) (hVc : ∀ i, Continuous (V i))
    {t : ℝ} (h1 : 536 ≤ |t|) (h2 : |t| ≤ 538) :
    trialDist 0 (13 / 8) V (cfC h138) t ≤ (mkCell 536 538).TD K0 :=
  cell_sound const_ok cell_ok hV hVc (by simpa [mkCell] using h1) (by simpa [mkCell] using h2)

set_option maxRecDepth 100000 in
theorem td_value : (mkCell 536 538).TD K0 ≤ 110473307871858099 / 10 ^ 20 * (1 + 1 / 10 ^ 9) := by decide +kernel

end AEGIS.CvSTraceTDSoundProbeL138V1

#print axioms AEGIS.CvSTraceTDSoundProbeL138V1.trialDist_le_cell
#print axioms AEGIS.CvSTraceTDSoundProbeL138V1.td_value

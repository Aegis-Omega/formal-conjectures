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
import CvSTauPrimeL12V1
import CvSExpL138V1

/-!
# The trace-distance cell bound `TD` at `L = 13/8`, `K = 360`, with clipped trigonometric enclosures

The rational definitions of `CvSTraceCellL85V1` (constants, Cramer numerator coefficients, `Cell.TD`) at `LT = 13/8`,
`K = 360` atoms per side (`e^{−13/16}` from `CvSExpL138V1`), with `Cell.cl/ch/sl/sh` intersected with `[−1, 1]`.
`tdOk` collects the conditions of `cellOk` that concern `TD`. Rational arithmetic only: the soundness
`trialDist ≤ TD` for the 721-atom family is the `CvSTraceDistK156V1` → K = 360 port, not in this module. Not RH.
-/

namespace AEGIS.CvSTraceTDL138V1

open AEGIS.CvSTauL12V1 (piLo piHi rup rdn)
open AEGIS.CvSTauPrimeL12V1 (sinPiLo sinPiHi thLo)
open AEGIS.CvSExpL138V1 (e1316Lo e1316Hi)

def mlo (x1 x2 y1 y2 : ℚ) : ℚ := min (min (x1 * y1) (x1 * y2)) (min (x2 * y1) (x2 * y2))
def mhi (x1 x2 y1 y2 : ℚ) : ℚ := max (max (x1 * y1) (x1 * y2)) (max (x2 * y1) (x2 * y2))

/-! ### Constants -/

def xL : ℚ := e1316Lo
def xH : ℚ := e1316Hi
def yL : ℚ := 1 / e1316Hi
def yH : ℚ := 1 / e1316Lo
def hL : ℚ := 16 * piLo / 13
def nG00 : ℚ := 1 - xL ^ 2
def nG11 : ℚ := yH ^ 2 - 1
def Dlo : ℚ := xL ^ 2 + yL ^ 2 - 2 - 169 / 64
def tb0 : ℚ := rup ((1 - xL) ^ 2 * (8 / 13) * (2 / (hL * (hL * 360))))
def tb1 : ℚ := rup ((yH - 1) ^ 2 * (8 / 13) * (2 / (hL * (hL * 360))))

structure Consts where
  rho0 : ℚ
  rho1 : ℚ

def Consts.r00 (k : Consts) : ℚ := k.rho0 ^ 2
def Consts.r11 (k : Consts) : ℚ := k.rho1 ^ 2
def Consts.r01 (k : Consts) : ℚ := k.rho0 * k.rho1
def Consts.dd (k : Consts) : ℚ :=
  nG00 * k.r11 + nG11 * k.r00 + 13 / 8 * k.r01 + 13 / 8 * k.r01 + k.r00 * k.r11 + k.r01 * k.r01
def Consts.Den (k : Consts) : ℚ := Dlo - k.dd

def Yb0 : ℚ := 2 * (xH + 1)
def Yb1 : ℚ := 2 * (yH + 1)

def constOk (k : Consts) : Bool :=
  decide (0 ≤ k.rho0) && decide (0 ≤ k.rho1) && decide (tb0 ≤ k.rho0 ^ 2) &&
    decide (tb1 ≤ k.rho1 ^ 2) && decide (0 < k.Den)

/-- Rational enclosures of the closed-form coefficients of one Cramer numerator. -/
structure NC where
  p0 : ℚ
  p2 : ℚ
  q0l : ℚ
  q0h : ℚ
  q2l : ℚ
  q2h : ℚ
  rl : ℚ
  rh : ℚ

def mkNC (u1l u1h u2l u2h v1l v1h v2l v2h : ℚ) : NC :=
  ⟨rup (mhi u1l u1h u1l u1h + mhi v1l v1h v1l v1h), rup (mhi u2l u2h u2l u2h + mhi v2l v2h v2l v2h),
    rdn (mlo u1l u1h v1l v1h), rup (mhi u1l u1h v1l v1h),
    rdn (mlo u2l u2h v2l v2h), rup (mhi u2l u2h v2l v2h),
    rdn (mlo u2l u2h v1l v1h - mhi u1l u1h v2l v2h), rup (mhi u2l u2h v1l v1h - mlo u1l u1h v2l v2h)⟩

def nc0 : NC := mkNC ((21 / 8 * yL - xH) / 2) ((21 / 8 * yH - xL) / 2) (-(5 / 8) * yH - xH)
  (-(5 / 8) * yL - xL) ((yL ^ 2 + 5 / 8) / 2) ((yH ^ 2 + 5 / 8) / 2) (yL ^ 2 - 21 / 8) (yH ^ 2 - 21 / 8)

def nc1 : NC := mkNC ((-(5 / 8) * xH - yH) / 2) ((-(5 / 8) * xL - yL) / 2) (yL - 21 / 8 * xH)
  (yH - 21 / 8 * xL) ((xL ^ 2 - 21 / 8) / 2) ((xH ^ 2 - 21 / 8) / 2) (-(5 / 8) - xH ^ 2)
  (-(5 / 8) - xL ^ 2)

/-! ### Cells -/

structure Cell where
  a : ℚ
  b : ℚ
  s : ℚ
  eps : ℚ
  al : ℚ
  n0 : ℚ
  n1 : ℚ

def Cell.ul (c : Cell) : ℚ := c.a * (13 / 8) / piHi
def Cell.uh (c : Cell) : ℚ := c.b * (13 / 8) / piLo
def Cell.cl (c : Cell) : ℚ := max (-1) (rdn (sinPiLo (c.ul + 1 / 2) (c.uh + 1 / 2)))
def Cell.ch (c : Cell) : ℚ := min 1 (rup (sinPiHi (c.ul + 1 / 2) (c.uh + 1 / 2)))
def Cell.sl (c : Cell) : ℚ := max (-1) (rdn (sinPiLo c.ul c.uh))
def Cell.sh (c : Cell) : ℚ := min 1 (rup (sinPiHi c.ul c.uh))
def Cell.tail (c : Cell) : ℚ := 1 / (hL * (hL * 360 - c.b)) + 1 / (hL * (hL * 360 + c.a))
def Cell.Aup (c : Cell) : ℚ := (2 - 2 * c.cl) * (8 / 13) * c.tail

def Cell.Pup (c : Cell) (k : NC) : ℚ :=
  k.p0 + k.p2 * c.b ^ 2 +
    mhi (-2 * (k.q0h + mhi k.q2l k.q2h (c.a ^ 2) (c.b ^ 2)))
      (-2 * (k.q0l + mlo k.q2l k.q2h (c.a ^ 2) (c.b ^ 2))) c.cl c.ch +
    mhi (2 * mlo k.rl k.rh c.a c.b) (2 * mhi k.rl k.rh c.a c.b) c.sl c.sh

def Cell.d0 (c : Cell) (k : Consts) : ℚ :=
  nG11 * (c.al * k.rho0) + k.r11 * Yb0 + k.r11 * (c.al * k.rho0) + 13 / 8 * (c.al * k.rho1) +
    k.r01 * Yb1 + k.r01 * (c.al * k.rho1)

def Cell.d1 (c : Cell) (k : Consts) : ℚ :=
  nG00 * (c.al * k.rho1) + k.r00 * Yb1 + k.r00 * (c.al * k.rho1) + 13 / 8 * (c.al * k.rho0) +
    k.r01 * Yb0 + k.r01 * (c.al * k.rho0)

def Cell.G2 (c : Cell) (k : Consts) : ℚ :=
  ((c.n0 + c.d0 k) ^ 2 + (c.n1 + c.d1 k) ^ 2) / k.Den ^ 2

def Cell.TD (c : Cell) (k : Consts) : ℚ :=
  rup ((1 + c.eps) * c.Aup + (1 + 1 / c.eps) * c.G2 k * (tb0 + tb1))

def tdOk (c : Cell) : Bool :=
  decide (0 ≤ c.a) && decide (c.a < c.b) && decide (c.b < hL * 360) &&
    decide (|thLo c.ul| ≤ 2) && decide (|thLo (c.ul + 1 / 2)| ≤ 2) &&
    decide (0 ≤ c.al) && decide (c.Aup ≤ c.al ^ 2) && decide (0 < c.eps) &&
    decide (0 ≤ c.n0) && decide (c.Pup nc0 ≤ c.n0 ^ 2 * (c.a ^ 2 + 1 / 4) ^ 2) &&
    decide (0 ≤ c.n1) && decide (c.Pup nc1 ≤ c.n1 ^ 2 * (c.a ^ 2 + 1 / 4) ^ 2)

def nsqrtAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if (x + n / x) / 2 < x then nsqrtAux n f ((x + n / x) / 2) else x

def nsqrt (n : ℕ) : ℕ := nsqrtAux n 256 n

/-- A rational near `√q` from above (only used to propose data; `cellOk` checks it). -/
def sqrtUp (q : ℚ) : ℚ := ((nsqrt (⌈q * 2 ^ 64⌉).toNat + 1 : ℕ) : ℚ) / 2 ^ 32

/-- `sqrtUp` at `2⁻⁶⁴` resolution (only proposes data; `tdOk` re-checks it). -/
def sqrtUp64 (q : ℚ) : ℚ := ((nsqrt (⌈q * 2 ^ 128⌉).toNat + 1 : ℕ) : ℚ) / 2 ^ 64

def K0 : Consts := ⟨sqrtUp tb0, sqrtUp tb1⟩

/-- Proposed cell data from `[a, b]`; `tdOk` and `constOk` re-check it. -/
def mkCell (a b : ℚ) : Cell :=
  let c0 : Cell := ⟨a, b, 0, 1, 0, 0, 0⟩
  let al := sqrtUp64 c0.Aup
  let n0 := sqrtUp64 (c0.Pup nc0) / (a ^ 2 + 1 / 4)
  let n1 := sqrtUp64 (c0.Pup nc1) / (a ^ 2 + 1 / 4)
  let c1 : Cell := ⟨a, b, 0, 1, al, n0, n1⟩
  let B := c1.G2 K0 * (tb0 + tb1)
  ⟨a, b, 0, sqrtUp64 (B / max c1.Aup (1 / 2 ^ 200)) + 1 / 2 ^ 20, al, n0, n1⟩

end AEGIS.CvSTraceTDL138V1

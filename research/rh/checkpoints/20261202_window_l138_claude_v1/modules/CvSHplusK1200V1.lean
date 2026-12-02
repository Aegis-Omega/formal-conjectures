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
import CvSDiagTelV1
import CvSTauPrimeL12V1
import CvSQuadV1

/-!
# `h₊` for `r²` in a rational interval, with `K = 1200` series terms

Window-free slice of `CvSDiagL12V1` (logarithms of positive rationals, interval division,
`hplus_bounds`, and the window-free pieces `fLo fHi gDLo gDHi` of the diagonal series), re-run
with `K = 1200` terms of `CvSDiagTelV1.hplus_tel` instead of `40`: `aK = c_1200 − 1 = 4799/2`, so
the telescoped tail `1/(4 aK⁴)` drops from about `6·10⁻⁹` to about `7.5e-15`.
Generated mechanically by `port_hplus.py` from the lab source; proofs unchanged. Not RH.
-/

open Finset

namespace AEGIS.CvSHplusK1200V1

open AEGIS.CvSArchSourceV1 AEGIS.CvSDigammaSeriesV1 AEGIS.CvSDiagTelV1
open AEGIS.CvSTauL12V1 AEGIS.CvSTauPrimeL12V1

/-! ### Logarithms of positive rationals -/

/-- `⌊log₂ x⌋` for `1 ≤ x < 2^64` by structural recursion (kernel-friendly). -/
def lg2 : ℕ → ℚ → ℕ
  | 0, _ => 0
  | f + 1, x => if 2 ≤ x then lg2 f (x / 2) + 1 else 0

/-- `y = 1 − 2^e/x`, so that `log x = e log 2 − log(1 − y)`. -/
def yOf (x : ℚ) : ℚ := 1 - 2 ^ lg2 64 x / x

def logLoQ (x : ℚ) : ℚ :=
  lg2 64 x * l2Lo + logSum (rdn (yOf x)) 64 - rdn (yOf x) ^ 65 / (1 - rdn (yOf x))

def logHiQ (x : ℚ) : ℚ :=
  lg2 64 x * l2Hi + logSum (rup (yOf x)) 64 + rup (yOf x) ^ 65 / (1 - rup (yOf x))

def logOk (x : ℚ) : Bool :=
  decide (0 < x) && decide (0 ≤ rdn (yOf x)) && decide (rup (yOf x) < 1)

theorem log_bounds {x : ℚ} (h : logOk x = true) :
    (logLoQ x : ℝ) ≤ Real.log x ∧ Real.log x ≤ logHiQ x := by
  simp only [logOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx, hyl⟩, hyh⟩ := h
  simp only [logLoQ, logHiQ]
  push_cast [logSum_cast]
  have hyle := rdn_le (yOf x)
  have hyge := le_rup (yOf x)
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hy : ((yOf x : ℚ) : ℝ) = 1 - 2 ^ lg2 64 x / (x : ℝ) := by simp [yOf]
  have hy1 : ((yOf x : ℚ) : ℝ) < 1 := by
    rw [hy]; have : (0 : ℝ) < 2 ^ lg2 64 x / x := by positivity
    linarith
  have hlogx : Real.log x = (lg2 64 x : ℝ) * Real.log 2 - Real.log (1 - (yOf x : ℝ)) := by
    rw [hy, show (1 : ℝ) - (1 - 2 ^ lg2 64 x / (x : ℝ)) = 2 ^ lg2 64 x / x by ring,
      Real.log_div (by positivity) hxr.ne', Real.log_pow]
    ring
  have hyl0 : (0 : ℝ) ≤ (rdn (yOf x) : ℝ) := by exact_mod_cast hyl
  have hyl1 : (rdn (yOf x) : ℝ) < 1 := lt_of_le_of_lt hyle hy1
  have hyh1 : (rup (yOf x) : ℝ) < 1 := by exact_mod_cast hyh
  have hyh0 : (0 : ℝ) ≤ (rup (yOf x) : ℝ) := le_trans hyl0 (le_trans hyle hyge)
  have hL := Real.abs_log_sub_add_sum_range_le (x := (rdn (yOf x) : ℝ))
    (by rw [abs_of_nonneg hyl0]; exact hyl1) 64
  have hU := Real.abs_log_sub_add_sum_range_le (x := (rup (yOf x) : ℝ))
    (by rw [abs_of_nonneg hyh0]; exact hyh1) 64
  rw [abs_of_nonneg hyl0] at hL
  rw [abs_of_nonneg hyh0] at hU
  have hL' := abs_le.mp hL
  have hU' := abs_le.mp hU
  have mono1 : Real.log (1 - (yOf x : ℝ)) ≤ Real.log (1 - (rdn (yOf x) : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have mono2 : Real.log (1 - (rup (yOf x) : ℝ)) ≤ Real.log (1 - (yOf x : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have l2 := log2_bounds
  have he : (0 : ℝ) ≤ (lg2 64 x : ℝ) := Nat.cast_nonneg _
  have m1 : (lg2 64 x : ℝ) * l2Lo ≤ (lg2 64 x : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left l2.1 he
  have m2 : (lg2 64 x : ℝ) * Real.log 2 ≤ (lg2 64 x : ℝ) * l2Hi := mul_le_mul_of_nonneg_left l2.2 he
  rw [hlogx]
  constructor <;> linarith

/-! ### Interval division -/

def idivLo (nl _nh dl dh : ℚ) : ℚ := if 0 ≤ nl then nl / dh else nl / dl
def idivHi (_nl nh dl dh : ℚ) : ℚ := if 0 ≤ nh then nh / dl else nh / dh

theorem idiv_bounds {n d : ℝ} {nl nh dl dh : ℚ} (h1 : (nl : ℝ) ≤ n) (h2 : n ≤ nh)
    (h3 : (dl : ℝ) ≤ d) (h4 : d ≤ dh) (h5 : 0 < dl) :
    (idivLo nl nh dl dh : ℝ) ≤ n / d ∧ n / d ≤ idivHi nl nh dl dh := by
  have hdl : (0 : ℝ) < dl := by exact_mod_cast h5
  have hd : 0 < d := lt_of_lt_of_le hdl h3
  have hdh : (0 : ℝ) < dh := lt_of_lt_of_le hd h4
  constructor
  · simp only [idivLo]
    split_ifs with h
    · have h' : (0 : ℝ) ≤ nl := by exact_mod_cast h
      push_cast
      rw [div_le_div_iff₀ hdh hd]; nlinarith
    · have h' : (nl : ℝ) < 0 := by exact_mod_cast (not_le.mp h)
      push_cast
      rw [div_le_div_iff₀ hdl hd]; nlinarith
  · simp only [idivHi]
    split_ifs with h
    · have h' : (0 : ℝ) ≤ nh := by exact_mod_cast h
      push_cast
      rw [div_le_div_iff₀ hd hdl]; nlinarith
    · have h' : (nh : ℝ) < 0 := by exact_mod_cast (not_le.mp h)
      push_cast
      rw [div_le_div_iff₀ hd hdh]; nlinarith

/-! ### `h₊(r)` for `r²` in a rational interval (`K = 1200`) -/

/-- `c_1200 − 1 = 4799/2`. -/
def aK : ℚ := 4799 / 2

theorem aK_cast : (aK : ℝ) = archWidth 1200 - 1 := by simp [aK, archWidth]; norm_num

def SLo (q : ℚ) : ℚ := ∑ k ∈ range 1200, rdn (2 * cw k / (cw k ^ 2 + q))
def SHi (q : ℚ) : ℚ := ∑ k ∈ range 1200, rup (2 * cw k / (cw k ^ 2 + q))

theorem S_bounds {r : ℝ} {ql qh : ℚ} (h0 : 0 ≤ ql) (h1 : (ql : ℝ) ≤ r ^ 2) (h2 : r ^ 2 ≤ qh) :
    (SLo qh : ℝ) ≤ ∑ k ∈ range 1200, 2 * archWidth k / (archWidth k ^ 2 + r ^ 2) ∧
      ∑ k ∈ range 1200, 2 * archWidth k / (archWidth k ^ 2 + r ^ 2) ≤ ((SHi ql : ℚ) : ℝ) := by
  have h0' : (0 : ℝ) ≤ ql := by exact_mod_cast h0
  have hcast : ∀ (k : ℕ) (q : ℚ), (((2 * cw k / (cw k ^ 2 + q)) : ℚ) : ℝ) =
      2 * archWidth k / (archWidth k ^ 2 + (q : ℝ)) := fun k q => by push_cast [cw_cast]; ring
  simp only [SLo, SHi]
  push_cast
  constructor
  · refine sum_le_sum fun k _ => ?_
    have hc := archWidth_pos k
    have t := rdn_le (2 * cw k / (cw k ^ 2 + qh))
    rw [hcast] at t
    have u : 2 * archWidth k / (archWidth k ^ 2 + (qh : ℝ)) ≤
        2 * archWidth k / (archWidth k ^ 2 + r ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact t.trans u
  · refine sum_le_sum fun k _ => ?_
    have hc := archWidth_pos k
    have t := le_rup (2 * cw k / (cw k ^ 2 + ql))
    rw [hcast] at t
    have u : 2 * archWidth k / (archWidth k ^ 2 + r ^ 2) ≤
        2 * archWidth k / (archWidth k ^ 2 + (ql : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact u.trans t

/-- `log π` bounds (precomputed, checked once by `lpi_check`). -/
def lpiLo : ℚ := 21116539237790634171 / 18446744073709551616
def lpiHi : ℚ := 21116539237790634177 / 18446744073709551616

theorem lpi_check : logOk piLo = true ∧ logOk piHi = true ∧ lpiLo ≤ logLoQ piLo ∧
    logHiQ piHi ≤ lpiHi := by decide +kernel

theorem lpi_bounds : (lpiLo : ℝ) ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ lpiHi := by
  obtain ⟨h1, h2, h3, h4⟩ := lpi_check
  have a := log_bounds h1
  have b := log_bounds h2
  have hp := pi_bounds
  have hp0 : (0 : ℝ) < piLo := by norm_num [piLo]
  have m1 : Real.log piLo ≤ Real.log Real.pi := Real.log_le_log hp0 hp.1.le
  have m2 : Real.log Real.pi ≤ Real.log piHi := Real.log_le_log Real.pi_pos hp.2.le
  have h3' : (lpiLo : ℝ) ≤ logLoQ piLo := by exact_mod_cast h3
  have h4' : (logHiQ piHi : ℝ) ≤ lpiHi := by exact_mod_cast h4
  constructor <;> linarith [a.1, b.2]

def hpLo (ql qh : ℚ) : ℚ :=
  -SHi ql + logLoQ (aK ^ 2 + ql) / 2 - l2Hi +
    idivLo (aK ^ 2 - qh) (aK ^ 2 - ql) ((aK ^ 2 + ql) ^ 2) ((aK ^ 2 + qh) ^ 2) / 6 -
    1 / (4 * aK ^ 4) - lpiHi

def hpHi (ql qh : ℚ) : ℚ :=
  -SLo qh + logHiQ (aK ^ 2 + qh) / 2 - l2Lo +
    idivHi (aK ^ 2 - qh) (aK ^ 2 - ql) ((aK ^ 2 + ql) ^ 2) ((aK ^ 2 + qh) ^ 2) / 6 +
    1 / (4 * aK ^ 4) - lpiLo

/-- **`h₊(r)` from `r² ∈ [ql, qh]`** (via `CvSDiagTelV1.hplus_tel` at `K = 1200`). -/
theorem hplus_bounds {r : ℝ} {ql qh : ℚ} (h0 : 0 ≤ ql) (h1 : (ql : ℝ) ≤ r ^ 2) (h2 : r ^ 2 ≤ qh)
    (hl : logOk (aK ^ 2 + ql) = true) (hh : logOk (aK ^ 2 + qh) = true) :
    (hpLo ql qh : ℝ) ≤ hplus r ∧ hplus r ≤ hpHi ql qh := by
  have T := abs_le.mp (hplus_tel r (K := 1200) (by norm_num))
  rw [← aK_cast] at T
  have S := S_bounds h0 h1 h2
  have L1 := log_bounds hl
  have L2 := log_bounds hh
  push_cast at L1 L2
  have h0' : (0 : ℝ) ≤ ql := by exact_mod_cast h0
  have ha : (0 : ℝ) < aK := by norm_num [aK]
  have g1 : Real.log ((aK : ℝ) ^ 2 + ql) ≤ Real.log ((aK : ℝ) ^ 2 + r ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have g2 : Real.log ((aK : ℝ) ^ 2 + r ^ 2) ≤ Real.log ((aK : ℝ) ^ 2 + qh) :=
    Real.log_le_log (by positivity) (by linarith)
  have C := idiv_bounds (n := (aK : ℝ) ^ 2 - r ^ 2) (d := ((aK : ℝ) ^ 2 + r ^ 2) ^ 2)
    (nl := aK ^ 2 - qh) (nh := aK ^ 2 - ql) (dl := (aK ^ 2 + ql) ^ 2) (dh := (aK ^ 2 + qh) ^ 2)
    (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (by push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (pow_pos (by have : (0 : ℚ) < aK ^ 2 := by norm_num [aK]
                 linarith) 2)
  have P := lpi_bounds
  have l2 := log2_bounds
  simp only [hpLo, hpHi]
  push_cast
  constructor <;> linarith [T.1, T.2, S.1, S.2, L1.1, L2.2, C.1, C.2]

def fLo (k : ℕ) (ql qh : ℚ) : ℚ :=
  idivLo (cw k ^ 2 - qh) (cw k ^ 2 - ql) ((cw k ^ 2 + ql) ^ 2) ((cw k ^ 2 + qh) ^ 2)
def fHi (k : ℕ) (ql qh : ℚ) : ℚ :=
  idivHi (cw k ^ 2 - qh) (cw k ^ 2 - ql) ((cw k ^ 2 + ql) ^ 2) ((cw k ^ 2 + qh) ^ 2)

def gDLo (ql qh : ℚ) : ℚ := aK / (aK ^ 2 + qh) / 2 -
  idivHi (aK ^ 3 - 3 * aK * qh) (aK ^ 3 - 3 * aK * ql) ((aK ^ 2 + ql) ^ 3) ((aK ^ 2 + qh) ^ 3) / 6
def gDHi (ql qh : ℚ) : ℚ := aK / (aK ^ 2 + ql) / 2 -
  idivLo (aK ^ 3 - 3 * aK * qh) (aK ^ 3 - 3 * aK * ql) ((aK ^ 2 + ql) ^ 3) ((aK ^ 2 + qh) ^ 3) / 6

end AEGIS.CvSHplusK1200V1

#print axioms AEGIS.CvSHplusK1200V1.hplus_bounds

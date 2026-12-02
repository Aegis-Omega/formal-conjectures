import Hfin1500LowFormBound
import Hfin1500RankOne
import Hfin1500ArchivePair

open Finset AEGIS.CvSGramTail2V1 AEGIS.CvSMomentBasisV1 AEGIS.CvSLowBlockMatrixV1
open scoped ComplexConjugate

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option maxHeartbeats 0
set_option exponentiation.threshold 600

abbrev highFreq : Finset ℤ := (Icc (-1500) 1500).filter (· ∉ freq)

def highPower (t : ℤ → ℤ) (j : ℕ) (a : ℤ) : ℤ :=
  if j = 0 then 2 ^ 128 else if j = 1 then t a * 2 ^ 79 else t a ^ 2 * 2 ^ 30

def highDivSum (t : ℤ → ℤ) (j : ℕ) (n : ℤ) : ℤ :=
  ∑ a ∈ highFreq, highPower t j a / (a - n)

def highKernel (t : ℤ → ℤ) (j : ℕ) (n m : ℤ) : ℤ :=
  if n = m then ∑ a ∈ highFreq, highPower t j a / (a - n) ^ 2
  else if m < n then (highDivSum t j n - highDivSum t j m) / (n - m)
  else (highDivSum t j m - highDivSum t j n) / (m - n)

def highRounded (t : ℤ → ℤ) (n m : ℤ) : ℤ :=
  highKernel t 2 n m - ((t n + t m) * highKernel t 1 n m) / 2 ^ 49 +
    (t n * t m * highKernel t 0 n m) / 2 ^ 98

def harmRounded (k : ℤ) : ℤ :=
  ∑ j ∈ range k.toNat, (2 ^ 128 : ℤ) / (j + 1 : ℕ)

def psiRounded (k : ℤ) : ℤ := 2 ^ 128 / k + 2 ^ 127 / k ^ 2 + 2 ^ 128 / (6 * k ^ 3)

private def tailDiv (n m : ℤ) : ℤ :=
  (harmRounded (1500 - m) - harmRounded (1500 - n) +
    harmRounded (1500 + n) - harmRounded (1500 + m)) / (n - m)

def tailRounded (n m : ℤ) : ℤ :=
  if n = m then psiRounded (1500 - n + 1) + psiRounded (1500 + n + 1)
  else if m < n then tailDiv n m else tailDiv m n

def archiveHigh (t : ℤ → ℤ) (n m : ℤ) : ℤ :=
  (4940384895044736866 * highRounded t n m) / 2 ^ 64

def archiveTail (t : ℤ → ℤ) (n m : ℤ) : ℤ :=
  (11856923748107368476 * ((t n * t m * tailRounded n m) / 2 ^ 98)) / 2 ^ 64 +
    (3057392480761971442453 * tailRounded n m) / 2 ^ 64

def archiveZ (t d : ℤ → ℤ) (n m : ℤ) : ℤ :=
  63 * entryInt t d n m - archiveHigh t n m - archiveTail t n m -
    (if n = m then 170866218 * 2 ^ 64 else 0)

def archiveP (t d : ℤ → ℤ) : Fin 719 → Fin 719 → ℤ :=
  Pentry (archiveZ t d) (archiveV (entryInt t d) archiveG0)
    (archiveV (entryInt t d) archiveG1) archiveGam0 archiveGam1

def energyMid (c : Fin 719 → ℂ) : ℝ := ∑ n ∈ freq, ‖midCoeff c n‖ ^ 2

def correctionError (E : ℤ → ℤ → ℤ) (c : Fin 719 → ℂ) : ℝ :=
  (1001 / ((1 - 1 / 10 ^ 15) ^ 2 * A0)) *
    ‖dot (yRow c) (fun n => (g0 n : ℂ)) - midPair (archiveV E archiveG0) c‖ ^ 2 +
  (1001 / ((1 - 1 / 10 ^ 15) ^ 2 * A1)) *
    ‖dot (yRow c) (fun n => (g1 n : ℂ)) - midPair (archiveV E archiveG1) c‖ ^ 2

private theorem diagMid (c : Fin 719 → ℂ) :
    midQuad (fun n m => if n = m then 170866218 * 2 ^ 64 else 0) c =
      ((170866218 : ℂ) / 2 ^ 64) * (energyMid c : ℂ) := by
  unfold midQuad energyMid
  rw [Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_eq_single n]
  · simp only [if_pos rfl, Complex.mul_conj, ← Complex.sq_norm]
    push_cast
    ring
  · intro m _ hm
    simp [Ne.symm hm]
  · exact fun h => False.elim (h hn)

theorem archiveZ_form (t d : ℤ → ℤ) (c : Fin 719 → ℂ) :
    (midQuad (archiveZ t d) c).re =
      63 * (midQuad (entryInt t d) c).re - (midQuad (archiveHigh t) c).re -
        (midQuad (archiveTail t) c).re - (170866218 / (2 : ℝ) ^ 64) * energyMid c := by
  have e : midQuad (archiveZ t d) c =
      63 * midQuad (entryInt t d) c - midQuad (archiveHigh t) c -
        midQuad (archiveTail t) c -
          midQuad (fun n m => if n = m then 170866218 * 2 ^ 64 else 0) c := by
    simp only [midQuad, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    unfold archiveZ
    push_cast
    ring
  rw [e, diagMid]
  simp only [Complex.sub_re]
  norm_num [Complex.mul_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im]

def scaledPForm (t d : ℤ → ℤ) (c : Fin 719 → ℂ) : ℝ :=
  (2 ^ 40 / (169 : ℝ) ^ 2) *
    ((∑ i, ∑ j, c i * conj (c j) * (archiveP t d i j : ℂ)) / 2 ^ 528).re

/-- At the exact analytic scale, the budget comparison uses only the
specific low, high, tail and correction allowances displayed below. -/
theorem scaledP_le_gap (t d : ℤ → ℤ) (c : Fin 719 → ℂ) (eq ei eo et : ℝ)
    (hQ : (midQuad (entryInt t d) c).re - eq * energyMid c ≤ lowForm 5 center c)
    (hin : correctionError (entryInt t d) c ≤ ei * energyMid c)
    (hout : (∑ n ∈ highFreq, ‖yRow c n‖ ^ 2) ≤
      (midQuad (archiveHigh t) c).re + eo * energyMid c)
    (htail : gramTail2 5 (13 / 8) (lowFreq (fun i => sinSqSupport (center i)))
      (AEGIS.CvSLowBlockMatrixV1.lowCoeff (13 / 8) (fun i => sinSqSupport (center i))
        (fun i => sinSqWeight (center i)) c) 19 (7 / 5) 1500 ≤
      (midQuad (archiveTail t) c).re + et * energyMid c)
    (hroom : 63 * eq + ei + eo + et ≤ 170866218 / (2 : ℝ) ^ 64) :
    scaledPForm t d c ≤ brow63 5 center c - rowBudget lam c := by
  let E := entryInt t d
  let V0 := archiveV E archiveG0
  let V1 := archiveV E archiveG1
  have hs : scaledPForm t d c =
      (midQuad (archiveZ t d) c).re -
        ((archiveGam0 : ℝ) / 2 ^ 64) * ‖midPair V0 c‖ ^ 2 -
        ((archiveGam1 : ℝ) / 2 ^ 64) * ‖midPair V1 c‖ ^ 2 := by
    unfold scaledPForm archiveP
    rw [certificate_form_scale]
    simp only [Complex.mul_conj, ← Complex.sq_norm]
    norm_num [Complex.mul_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, V0, V1, E]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  have hc := low_correction_energy_le c V0 V1
  change _ ≤ _ + _ + correctionError E c at hc
  rw [correction_energy] at hc
  rw [hs, archiveZ_form, brow63, rowBudget_eq_corrections]
  have henergy : 0 ≤ energyMid c := sum_nonneg fun _ _ => sq_nonneg _
  have hb := mul_le_mul_of_nonneg_right hroom henergy
  nlinarith only [hc, hin, hout, htail, hQ, hb]

end
end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.archiveZ_form
#print axioms AEGIS.Hfin1500Binding.scaledP_le_gap

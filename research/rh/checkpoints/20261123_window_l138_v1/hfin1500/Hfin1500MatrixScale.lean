import Hfin1500Pform

open Finset
open scoped BigOperators ComplexConjugate

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option maxHeartbeats 0
set_option exponentiation.threshold 600

def midCoeff (c : Fin 719 → ℂ) (n : ℤ) : ℂ := uvec c n * (midMode n : ℂ)

def midPair (v : ℤ → ℤ) (c : Fin 719 → ℂ) : ℂ :=
  ∑ n ∈ freq, midCoeff c n * ((v n : ℂ) / 2 ^ 138)

def midQuad (Z : ℤ → ℤ → ℤ) (c : Fin 719 → ℂ) : ℂ :=
  ∑ n ∈ freq, ∑ m ∈ freq,
    midCoeff c n * conj (midCoeff c m) * ((Z n m : ℂ) / 2 ^ 128)

private theorem midCoeff_eq (c : Fin 719 → ℂ) (n : ℤ) :
    midCoeff c n = uvec c n * (archivePhi n : ℂ) / (169 * 2 ^ 72) := by
  simp only [midCoeff, midMode, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

private theorem midPair_eq (v : ℤ → ℤ) (c : Fin 719 → ℂ) :
    midPair v c = projectedPairing v c / (169 * 2 ^ 210) := by
  unfold midPair projectedPairing
  rw [sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [midCoeff_eq, Int.cast_mul]
  ring

private theorem midQuad_eq (Z : ℤ → ℤ → ℤ) (c : Fin 719 → ℂ) :
    midQuad Z c = (∑ n ∈ freq, ∑ m ∈ freq,
      uvec c n * conj (uvec c m) * (archivePhi n * archivePhi m * Z n m : ℤ)) /
        (169^2 * 2 ^ 272) := by
  unfold midQuad
  simp only [sum_div]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  simp only [midCoeff_eq, map_mul, map_div₀, map_pow, map_ofNat, map_intCast, Int.cast_mul]
  ring

/-- The analytic form uses Vt at scale 2⁻¹³⁸. The stored exponent 528
differs from its denominator by the common positive factor 2⁴⁰/169². -/
theorem certificate_form_scale (Z : ℤ → ℤ → ℤ) (V0 V1 : ℤ → ℤ) (G0 G1 : ℤ)
    (c : Fin 719 → ℂ) :
    (∑ i, ∑ j, c i * conj (c j) * (Pentry Z V0 V1 G0 G1 i j : ℂ)) / 2 ^ 528 =
      ((169 : ℂ)^2 / 2 ^ 40) *
        (midQuad Z c - ((G0 : ℂ) / 2 ^ 64) * (midPair V0 c * conj (midPair V0 c)) -
          ((G1 : ℂ) / 2 ^ 64) * (midPair V1 c * conj (midPair V1 c))) := by
  rw [Pform_eq, midQuad_eq, midPair_eq, midPair_eq]
  simp only [map_mul, map_div₀, map_pow, map_ofNat]
  ring

end

end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.certificate_form_scale

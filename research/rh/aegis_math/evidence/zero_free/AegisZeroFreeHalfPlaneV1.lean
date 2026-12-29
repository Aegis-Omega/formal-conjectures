import Mathlib

/-!
# A zero-free half-plane for the family behind `SampleInput`

`ZeroFreeHalfPlane β`: for every Dirichlet character `ψ` modulo 18480 and every prime
`d ≡ 9239 (mod 18480)`, the functions `entireL ψ` and `entireL (quadTwist ψ d)` have no zero
`s` with `β < Re s`.

This is the family of `SampleInput` (`AegisMeshV1`). There `volume d 18480` is built from
`lambdaKResidueClass d q n = residueClass (1 : ZMod q) n * (1 - chiK d n)`, whose Dirichlet
series is expressed through
`logDerivMean d q s = (∑ ψ, (logDeriv (entireL (quadTwist ψ d)) s - logDeriv (entireL ψ) s) - 1) / φ q`
(`New/Reduction/Zeros/PrimeError.lean`). The second conjunct below is
`twistFree d 18480 s` (`AegisObstructionV1`) for every such `d` and every `s` with `β < Re s`.

`chiK`, `quadTwist` and `entireL` are verbatim copies of the definitions in
`FormalConjecturesUtil/AegisQ20/Lib/General/NumberTheory/ImaginaryQuadraticField.lean`
(namespace `New`). They use Mathlib only; equality with the originals is not checked here,
because that needs one module importing both.

Proved here, from Mathlib only:
* `ZeroFreeHalfPlane.mono`: the statement gets weaker as `β` grows;
* `zeroFreeHalfPlane_one`: it holds for `β = 1`;
* `riemannZeta_ne_zero_of_zeroFreeHalfPlane`: the trivial character gives `ζ s ≠ 0` for
  `β < Re s`, `s ≠ 1`;
* `riemannHypothesis_of_zeroFreeHalfPlane`: `ZeroFreeHalfPlane (1 / 2) → RiemannHypothesis`.

For `β = 1 / 2` the statement is GRH for this family; for any `β < 1` it contains a
zero-free half-plane `β < Re s` for `ζ`. The step from `ZeroFreeHalfPlane (1 / 2)` to
`SampleInput` (explicit formula) is not formalized here.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace AegisOmega.ZeroFree

open Complex

section Characters

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-! ### Verbatim copies of `New.chiK`, `New.quadTwist`, `New.entireL` -/

/-- For a prime d, the Legendre symbol (·/d) as an integer-valued Dirichlet character modulo d; for
d ≡ 3 mod 4 it is the character χ_K of K = ℚ(√−d). -/
def chiK : DirichletCharacter ℤ d := quadraticChar (ZMod d)

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

/-- The product of `χ`, a character modulo `N`, and the Legendre symbol `(·/d)`, as a character
modulo `N * d`. -/
def quadTwist : DirichletCharacter ℂ (N * d) :=
  χ.changeLevel ⟨d, rfl⟩ * .changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ℤ ℂ))

/-- The entire function equal to L(s, χ) if χ is not principal, and to the continuation of
(s − 1)L(s, χ) if χ is principal. -/
def entireL : ℂ → ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

end Characters

/-! ### The statement -/

/-- No zeros with `β < Re s`: for `entireL ψ`, every `ψ` modulo 18480, and for
`entireL (quadTwist ψ d)`, every prime `d ≡ 9239 (mod 18480)`. -/
def ZeroFreeHalfPlane (β : ℝ) : Prop :=
  (∀ ψ : DirichletCharacter ℂ 18480, ∀ s : ℂ, β < s.re → entireL ψ s ≠ 0) ∧
  ∀ (d : ℕ) [Fact d.Prime], d % 18480 = 9239 →
    ∀ s : ℂ, β < s.re → ∀ ψ : DirichletCharacter ℂ 18480, entireL (quadTwist ψ d) s ≠ 0

/-! ### Basic facts -/

theorem ZeroFreeHalfPlane.mono {β β' : ℝ} (hb : β ≤ β') (h : ZeroFreeHalfPlane β) :
    ZeroFreeHalfPlane β' := by
  refine ⟨fun ψ s hs => h.1 ψ s (lt_of_le_of_lt hb hs), ?_⟩
  intro d _ hd s hs ψ
  exact h.2 d hd s (lt_of_le_of_lt hb hs) ψ

theorem entireL_ne_zero_of_one_lt_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : entireL χ s ≠ 0 := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at hs
  unfold entireL
  split_ifs with h
  · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    exact mul_ne_zero (sub_ne_zero.2 hs1)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (Or.inr hs1) hs.le)
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl h) hs.le

/-- The statement holds for `β = 1`, by Mathlib's non-vanishing of `L(s, χ)` on `Re s ≥ 1`. -/
theorem zeroFreeHalfPlane_one : ZeroFreeHalfPlane 1 := by
  refine ⟨fun ψ s hs => entireL_ne_zero_of_one_lt_re ψ hs, ?_⟩
  intro d _ hd s hs ψ
  exact entireL_ne_zero_of_one_lt_re _ hs

/-- The trivial character modulo 18480 carries `ζ`: no zero of `ζ` with `β < Re s`. -/
theorem riemannZeta_ne_zero_of_zeroFreeHalfPlane {β : ℝ} (h : ZeroFreeHalfPlane β) {s : ℂ}
    (hs : β < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  apply h.1 1 s hs
  unfold entireL
  rw [if_pos rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
  show (s - 1) * DirichletCharacter.LFunctionTrivChar 18480 s = 0
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1, hz, mul_zero, mul_zero]

/-- For `β = 1 / 2` the statement implies the Riemann hypothesis: zeros with `Re s < 1 / 2`
are reflected by the functional equation of `completedRiemannZeta`. -/
theorem riemannHypothesis_of_zeroFreeHalfPlane (h : ZeroFreeHalfPlane (1 / 2)) :
    RiemannHypothesis := by
  intro s hz htriv hs1
  have key : ∀ w : ℂ, 1 / 2 < w.re → w ≠ 1 → riemannZeta w ≠ 0 := fun w hw hw1 =>
    riemannZeta_ne_zero_of_zeroFreeHalfPlane h hw hw1
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hz
      norm_num at hz
    have hΓ : Gammaℝ s ≠ 0 := by
      rw [Ne, Gammaℝ_eq_zero_iff]
      rintro ⟨n, rfl⟩
      rcases n with _ | m
      · simp at hs0
      · exact htriv ⟨m, by push_cast; ring⟩
    have hΛ : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
      exact hz.resolve_right hΓ
    have h1s0 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
    have hz' : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1s0, completedRiemannZeta_one_sub, hΛ, zero_div]
    refine key (1 - s) ?_ ?_ hz'
    · simp only [Complex.sub_re, Complex.one_re]
      linarith
    · intro h1
      apply hs0
      linear_combination -h1
  · exact heq
  · exact absurd hz (key s hgt hs1)

end AegisOmega.ZeroFree

#print axioms AegisOmega.ZeroFree.zeroFreeHalfPlane_one
#print axioms AegisOmega.ZeroFree.riemannZeta_ne_zero_of_zeroFreeHalfPlane
#print axioms AegisOmega.ZeroFree.riemannHypothesis_of_zeroFreeHalfPlane

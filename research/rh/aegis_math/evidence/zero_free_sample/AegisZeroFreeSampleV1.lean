import FormalConjecturesUtil.AegisQ20.AegisMeshV1
import FormalConjecturesUtil.AegisQ20.Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth
import FormalConjecturesUtil.AegisEvidence.AegisZeroFreeHalfPlaneV1

/-!
# From the zero-free half-plane to `SampleInput`

`AegisZeroFreeHalfPlaneV1` (HANDOFF §5 Q15) states `ZeroFreeHalfPlane β`: no zeros in `re s > β`
of the `L`-functions `entireL ψ` and `entireL (quadTwist ψ d)`, `ψ` mod `18480`,
`d ≡ 9239 mod 18480` prime. This file proves

`sampleInput_of_zeroFreeHalfPlane : ZeroFreeHalfPlane (1 / 2) → SampleInput`,

with `SampleInput` the real Q20 statement of `AegisMeshV1`. The route:

1. Borel–Carathéodory (from the Schwarz lemma) and Cauchy's estimate give
   `‖L'/L(z, χ)‖ ≤ C (1 + |im z|)^{1/2}` in `1/2 + δ ≤ re z ≤ 3`, from the growth
   `‖entireL χ s‖ ≤ (1 + 4N)(1 + ‖s‖)²` (`norm_regularL_le_linear`) and `‖L(2 + t i, χ)‖ ≥ 1/2`
   (the `3-4-1` inequality). So `G_q = logDerivMean d q` has that bound and is holomorphic in
   `re s > 1/2`.
2. `h(x) = (R_q(x) + c_q / x) 1_{x > 1}` has Mellin transform `H(s) = (c_q - G_q(1 - s)) / (s (1 - s))`
   in `re s < -1` (from `integral_primeRemainder`); `H` is holomorphic in `re s < 1/2` (the
   singularity at `0` is removable since `G_q(1) = c_q`).
3. Mellin inversion on `re s = -2` and a contour shift to `re s = b = 1 - β` give
   `R_q(x) ≤ K x^{-b}`.
4. `node_interval` turns this into `volume d 18480 n ≤ A n^β`, hence `Corners`.

The hypothesis is GRH for this family of `L`-functions; it is not proved here.
-/

noncomputable section

open Complex Set Filter Topology MeasureTheory Metric

namespace AegisOmega.ZeroFreeSample

/-- Borel–Carathéodory: if `P` is holomorphic on `ball z₀ R`, `P z₀ = 0` and `re P ≤ A` there,
with `0 < A`, then `‖P z‖ ≤ 2 A r / (R - r)` for `dist z z₀ ≤ r < R`. -/
lemma norm_le_of_re_le {P : ℂ → ℂ} {z₀ : ℂ} {R r A : ℝ} (hA : 0 < A) (hr : 0 ≤ r) (hrR : r < R)
    (hd : DifferentiableOn ℂ P (ball z₀ R)) (h0 : P z₀ = 0)
    (hre : ∀ z ∈ ball z₀ R, (P z).re ≤ A) {z : ℂ} (hz : dist z z₀ ≤ r) :
    ‖P z‖ ≤ 2 * A * r / (R - r) := by
  have hR : 0 < R := hr.trans_lt hrR
  have hden : ∀ z ∈ ball z₀ R, (2 * A : ℂ) - P z ≠ 0 := by
    intro z hz h
    have h' := congrArg Complex.re h
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
      zero_re] at h'
    linarith [hre z hz]
  set w : ℂ → ℂ := fun z ↦ P z / (2 * A - P z) with hw_def
  have hwd : DifferentiableOn ℂ w (ball z₀ R) :=
    hd.div ((differentiableOn_const _).sub hd) hden
  have hw0 : w z₀ = 0 := by simp [w, h0]
  have hmaps : MapsTo w (ball z₀ R) (closedBall (w z₀) 1) := by
    intro z hz
    rw [hw0, mem_closedBall, dist_zero_right, hw_def, norm_div,
      div_le_one (norm_pos_iff.2 (hden z hz)), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have h1 := hre z hz
    simp only [sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero,
      sub_im, mul_im, zero_mul, add_zero, zero_sub]
    nlinarith
  have hzR : z ∈ ball z₀ R := by rw [mem_ball]; linarith
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hwd hmaps hzR
  rw [hw0, dist_zero_right] at hsch
  have hwz : ‖w z‖ ≤ r / R := by
    calc ‖w z‖ ≤ 1 / R * dist z z₀ := hsch
      _ ≤ 1 / R * r := by gcongr
      _ = r / R := by ring
  have hPw : ‖P z‖ = ‖w z‖ * ‖(2 * A : ℂ) - P z‖ := by
    rw [hw_def, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hden z hzR))]
  have h2A : ‖(2 * A : ℂ) - P z‖ ≤ 2 * A + ‖P z‖ := by
    calc ‖(2 * A : ℂ) - P z‖ ≤ ‖(2 * A : ℂ)‖ + ‖P z‖ := norm_sub_le _ _
      _ = 2 * A + ‖P z‖ := by
        congr 1
        rw [show (2 * A : ℂ) = ((2 * A : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
  have h3 : ‖P z‖ ≤ r / R * (2 * A + ‖P z‖) :=
    calc ‖P z‖ = ‖w z‖ * ‖(2 * A : ℂ) - P z‖ := hPw
      _ ≤ r / R * (2 * A + ‖P z‖) := mul_le_mul hwz h2A (norm_nonneg _) (by positivity)
  have h4 : ‖P z‖ * (R - r) ≤ 2 * A * r := by
    have h5 : R * ‖P z‖ ≤ r * (2 * A + ‖P z‖) := by
      have := mul_le_mul_of_nonneg_left h3 hR.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hR.ne'] at this
    nlinarith
  rw [le_div_iff₀ (by linarith)]
  exact h4

/-- From Borel–Carathéodory and Cauchy's estimate: a holomorphic `f` without zeros on
`ball z₀ R` with `‖f‖ ≤ M` there and `m ≤ ‖f z₀‖` has
`‖f' / f (z)‖ ≤ 2 (log M - log m + 1) r / (R - r) / ρ` for `dist z z₀ ≤ r - ρ`. -/
lemma norm_logDeriv_le_of_bounds {f : ℂ → ℂ} {z₀ : ℂ} {R r ρ M m : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrR : r < R)
    (hd : DifferentiableOn ℂ f (ball z₀ R)) (hne : ∀ z ∈ ball z₀ R, f z ≠ 0)
    (hM : ∀ z ∈ ball z₀ R, ‖f z‖ ≤ M) (hm : 0 < m) (hm0 : m ≤ ‖f z₀‖)
    {z : ℂ} (hz : dist z z₀ ≤ r - ρ) :
    ‖logDeriv f z‖ ≤ 2 * (Real.log M - Real.log m + 1) * r / (R - r) / ρ := by
  have hR : 0 < R := by linarith
  have hz₀ : z₀ ∈ ball z₀ R := mem_ball_self hR
  have hopen : IsOpen (ball z₀ R) := isOpen_ball
  have hld : DifferentiableOn ℂ (fun z ↦ deriv f z / f z) (ball z₀ R) :=
    (hd.deriv hopen).div hd hne
  obtain ⟨g, hg⟩ := hld.isExactOn_ball
  set P : ℂ → ℂ := fun z ↦ g z - g z₀ with hP_def
  have hP : ∀ z ∈ ball z₀ R, HasDerivAt P (deriv f z / f z) z := fun z hz ↦
    (hg z hz).sub_const _
  have hPd : DifferentiableOn ℂ P (ball z₀ R) := fun z hz ↦
    (hP z hz).differentiableAt.differentiableWithinAt
  have hP0 : P z₀ = 0 := by simp [P]
  -- `f = f z₀ * exp P` on the ball
  have hQ : ∀ z ∈ ball z₀ R, HasDerivAt (fun z ↦ f z * Complex.exp (-P z)) 0 z := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z :=
      (hd.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have h := hfz.mul (hP z hz).neg.cexp
    have hfz' : f z * (deriv f z / f z) = deriv f z := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ (hne z hz)]
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    linear_combination (-Complex.exp (-P z)) * hfz'
  have hconst : ∀ z ∈ ball z₀ R, f z * Complex.exp (-P z) = f z₀ * Complex.exp (-P z₀) :=
    fun z hz ↦ hopen.is_const_of_deriv_eq_zero (convex_ball z₀ R).isPreconnected
      (fun z hz ↦ (hQ z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hQ z hz).deriv) hz hz₀
  have hfe : ∀ z ∈ ball z₀ R, f z = f z₀ * Complex.exp (P z) := by
    intro z hz
    have h := hconst z hz
    rw [hP0, neg_zero, Complex.exp_zero, mul_one] at h
    calc f z = f z * Complex.exp (-P z) * Complex.exp (P z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = f z₀ * Complex.exp (P z) := by rw [h]
  have hfz0 : 0 < ‖f z₀‖ := hm.trans_le hm0
  have hmM : m ≤ M := hm0.trans (hM z₀ hz₀)
  have hMpos : 0 < M := hm.trans_le hmM
  set A := Real.log M - Real.log m + 1 with hA_def
  have hA : 0 < A := by
    have := Real.log_le_log hm hmM
    linarith
  have hre : ∀ z ∈ ball z₀ R, (P z).re ≤ A := by
    intro z hz
    have h1 : ‖f z‖ = ‖f z₀‖ * Real.exp (P z).re := by
      rw [hfe z hz, norm_mul, Complex.norm_exp]
    have h2 : (P z).re = Real.log ‖f z‖ - Real.log ‖f z₀‖ := by
      rw [h1, Real.log_mul hfz0.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have h3 : Real.log ‖f z‖ ≤ Real.log M :=
      Real.log_le_log (norm_pos_iff.2 (hne z hz)) (hM z hz)
    have h4 : Real.log m ≤ Real.log ‖f z₀‖ := Real.log_le_log hm hm0
    linarith
  have hBC : ∀ w, dist w z₀ ≤ r → ‖P w‖ ≤ 2 * A * r / (R - r) := fun w hw ↦
    norm_le_of_re_le hA (by linarith) hrR hPd hP0 hre hw
  have hzball : z ∈ ball z₀ R := by rw [mem_ball]; linarith
  have hderiv : deriv P z = logDeriv f z := by rw [(hP z hzball).deriv, logDeriv_apply]
  rw [← hderiv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hρ.ne']
    exact hPd.mono (closedBall_subset_ball' (by linarith))
  · intro w hw
    apply hBC
    rw [mem_sphere] at hw
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
      _ ≤ ρ + (r - ρ) := by linarith
      _ = r := by ring

open New

section Entire

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- Polynomial growth: `‖entireL χ s‖ ≤ (1 + 4 N) (1 + ‖s‖)²` in `re s ≥ 1/2`. -/
lemma norm_entireL_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖entireL χ s‖ ≤ (1 + 4 * N) * (1 + ‖s‖) ^ 2 := by
  classical
  have hreg := norm_regularL_le_linear χ hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have heq : entireL χ s = regularL χ s * (if χ = 1 then s else 1) := by
    rw [regularL]
    split_ifs with h
    · exact (div_mul_cancel₀ _ hs0).symm
    · simp
  have hite : ‖(if χ = 1 then s else 1 : ℂ)‖ ≤ 1 + ‖s‖ := by
    split_ifs <;> simp
  rw [heq, norm_mul]
  have hn : 0 ≤ ‖s‖ := norm_nonneg _
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc ‖regularL χ s‖ * ‖(if χ = 1 then s else 1 : ℂ)‖ ≤ (1 + 4 * N * ‖s‖) * (1 + ‖s‖) :=
        mul_le_mul hreg hite (norm_nonneg _) (by positivity)
    _ ≤ (1 + 4 * N) * (1 + ‖s‖) ^ 2 := by nlinarith [mul_nonneg hN hn]

omit [NeZero N] in
/-- On `re s = 2`, from the `3-4-1` inequality: `‖L(2 + t i, χ)‖ ≥ 1/2`. -/
lemma half_le_norm_LSeries (t : ℝ) : 1 / 2 ≤ ‖LSeries (fun n : ℕ ↦ χ n) (2 + t * I)‖ := by
  have h341 := χ.norm_LSeries_product_ge_one (x := 1) one_pos t
  have e2 : (1 : ℂ) + ((1 : ℝ) : ℂ) + I * t = 2 + t * I := by push_cast; ring
  have e3 : (1 : ℂ) + ((1 : ℝ) : ℂ) + 2 * I * t = 2 + (2 * t : ℝ) * I := by push_cast; ring
  have e1 : (1 : ℂ) + ((1 : ℝ) : ℂ) = 2 := by norm_num
  rw [e2, e3, e1, norm_mul, norm_mul, norm_pow, norm_pow] at h341
  have hb1 : ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ N) n) 2‖ ≤ 2 := by
    have := norm_LSeries_char_le (1 : DirichletCharacter ℂ N) (s := 2) (A := 1) one_pos
      (by norm_num)
    linarith
  have hb2 : ‖LSeries (fun n : ℕ ↦ (χ ^ 2) n) (2 + (2 * t : ℝ) * I)‖ ≤ 2 := by
    have := norm_LSeries_char_le (χ ^ 2) (s := 2 + (2 * t : ℝ) * I) (A := 1) one_pos
      (by simp; norm_num)
    linarith
  set X := ‖LSeries (fun n : ℕ ↦ χ n) (2 + t * I)‖
  have key : 1 ≤ 16 * X ^ 4 := by
    calc (1 : ℝ) ≤ _ := h341
      _ ≤ 2 ^ 3 * X ^ 4 * 2 := by gcongr
      _ = 16 * X ^ 4 := by ring
  by_contra hX
  rw [not_le] at hX
  have : X ^ 4 < (1 / 2) ^ 4 := pow_lt_pow_left₀ hX (norm_nonneg _) (by norm_num)
  norm_num at this
  linarith

/-- `‖entireL χ (2 + t i)‖ ≥ 1/2`. -/
lemma half_le_norm_entireL (t : ℝ) : 1 / 2 ≤ ‖entireL χ (2 + t * I)‖ := by
  have hL := half_le_norm_LSeries χ t
  have hre : 1 < (2 + t * I : ℂ).re := by simp
  rw [entireL]
  split_ifs with hχ
  · subst hχ
    have hs1 : (2 + t * I : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1, norm_mul,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_eq_LSeries _ hre]
    have h1 : 1 ≤ ‖(2 + t * I : ℂ) - 1‖ := by
      calc (1 : ℝ) = |((2 + t * I : ℂ) - 1).re| := by norm_num
        _ ≤ ‖(2 + t * I : ℂ) - 1‖ := Complex.abs_re_le_norm _
    calc (1 / 2 : ℝ) ≤ 1 * ‖LSeries (fun n : ℕ ↦ (1 : DirichletCharacter ℂ N) n) (2 + t * I)‖ := by
          rw [one_mul]; exact hL
      _ ≤ _ := by gcongr
  · rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
    exact hL

/-- Under no zeros in `re s > 1/2`: `‖L'/L (z, χ)‖ ≤ C (1 + |im z|)^{1/2}` for
`1/2 + δ ≤ re z ≤ 3`. -/
lemma norm_logDeriv_entireL_le (hχ : ∀ s : ℂ, 1 / 2 < s.re → entireL χ s ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 3 →
      ‖logDeriv (entireL χ) z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 : ℝ) := by
  set c₀ : ℝ := Real.log (1 + 4 * N) + 2 * Real.log 5 + Real.log 2 + 1 with hc₀
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc₀0 : 0 ≤ c₀ := by
    have h1 : 0 ≤ Real.log (1 + 4 * N) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  refine ⟨24 * (c₀ + 4) / δ ^ 2, fun z hz1 hz3 ↦ ?_⟩
  set t := z.im with ht
  set z₀ : ℂ := 2 + t * I with hz₀
  set R : ℝ := 3 / 2 - δ / 4 with hR
  set r : ℝ := 3 / 2 - δ / 2 with hr
  set ρ : ℝ := δ / 2 with hρ
  set M : ℝ := (1 + 4 * N) * (5 * (1 + |t|)) ^ 2 with hM
  have hball : ∀ w ∈ ball z₀ R, 1 / 2 + δ / 4 < w.re ∧ ‖w‖ ≤ 4 + |t| := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - z₀)
    have h2 : (w - z₀).re = w.re - 2 := by simp [z₀]
    rw [h2] at h1
    have h3 : ‖z₀‖ ≤ 2 + |t| := by
      calc ‖z₀‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = 2 + |t| := by simp
    have h4 : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by
      calc ‖w‖ = ‖z₀ + (w - z₀)‖ := by ring_nf
        _ ≤ ‖z₀‖ + ‖w - z₀‖ := norm_add_le _ _
    constructor
    · linarith [neg_abs_le (w.re - 2)]
    · linarith
  have hbound := norm_logDeriv_le_of_bounds (f := entireL χ) (z₀ := z₀) (R := R) (r := r)
    (ρ := ρ) (M := M) (m := 1 / 2) (z := z) (by positivity) (by linarith) (by linarith)
    (fun w _ ↦ (analyticAt_entireL χ w).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ hχ w (by linarith [(hball w hw).1]))
    (fun w hw ↦ by
      have h1 := norm_entireL_le χ (s := w) (by linarith [(hball w hw).1])
      have h2 : 1 + ‖w‖ ≤ 5 * (1 + |t|) := by linarith [(hball w hw).2, abs_nonneg t]
      calc ‖entireL χ w‖ ≤ (1 + 4 * N) * (1 + ‖w‖) ^ 2 := h1
        _ ≤ M := by rw [hM]; gcongr)
    (by norm_num) (half_le_norm_entireL χ t)
    (by
      have hzz : z - z₀ = ((z.re - 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [z₀, t]
      rw [dist_eq_norm, hzz, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith)
  -- bound the constant
  set X : ℝ := (1 + |t|) ^ (1 / 2 : ℝ) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  have hlog : Real.log (1 + |t|) ≤ 2 * X := by
    have := Real.log_le_rpow_div (x := 1 + |t|) (ε := 1 / 2) (by positivity) (by norm_num)
    rw [hX]
    linarith
  have hlogM : Real.log M = Real.log (1 + 4 * N) + 2 * (Real.log 5 + Real.log (1 + |t|)) := by
    rw [hM, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by positivity)]
    push_cast
    ring
  have hlog2 : Real.log (1 / 2) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  set A : ℝ := Real.log M - Real.log (1 / 2) + 1 with hA
  have hA_le : A ≤ (c₀ + 4) * X := by
    rw [hA, hlogM, hlog2]
    nlinarith
  have hA0 : 0 ≤ A := by
    rw [hA, hlogM, hlog2]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + |t| by linarith [abs_nonneg t])
    nlinarith
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hRr : R - r = δ / 4 := by rw [hR, hr, hρ]; ring
  have e : 2 * A * r / (R - r) / ρ = 16 * A * r / δ ^ 2 := by
    rw [hRr, hρ]
    field_simp
    ring
  rw [e] at hbound
  calc ‖logDeriv (entireL χ) z‖ ≤ 16 * A * r / δ ^ 2 := hbound
    _ ≤ 24 * (c₀ + 4) / δ ^ 2 * X := by
      rw [div_mul_eq_mul_div]
      gcongr ?_ / _
      have hr' : r ≤ 3 / 2 := by linarith
      have hr0 : 0 ≤ r := by linarith
      calc 16 * A * r ≤ 16 * ((c₀ + 4) * X) * (3 / 2) := by gcongr
        _ = 24 * (c₀ + 4) * X := by ring

end Entire

section Mean

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

/-- If none of the `L`-functions in `G_q` vanish at `z`, then `G_q` is differentiable at `z`. -/
lemma differentiableAt_logDerivMean {z : ℂ}
    (h1 : ∀ ψ : DirichletCharacter ℂ q, entireL ψ z ≠ 0)
    (h2 : ∀ ψ : DirichletCharacter ℂ q, entireL (quadTwist ψ d) z ≠ 0) :
    DifferentiableAt ℂ (logDerivMean d q) z := by
  have : AnalyticAt ℂ (logDerivMean d q) z := by
    fun_prop (disch := first | exact h1 _ | exact h2 _) [logDerivMean, logDeriv]
  exact this.differentiableAt

/-- If none of the `L`-functions in `G_q` vanish in `re s > 1/2`, then
`‖G_q(z)‖ ≤ C (1 + |im z|)^{1/2}` for `1/2 + δ ≤ re z ≤ 3`. -/
lemma norm_logDerivMean_le
    (h1 : ∀ ψ : DirichletCharacter ℂ q, ∀ s : ℂ, 1 / 2 < s.re → entireL ψ s ≠ 0)
    (h2 : ∀ ψ : DirichletCharacter ℂ q, ∀ s : ℂ, 1 / 2 < s.re → entireL (quadTwist ψ d) s ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 3 →
      ‖logDerivMean d q z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 : ℝ) := by
  have : NeZero (q * d) := ⟨mul_ne_zero (NeZero.ne q) (Fact.out : d.Prime).ne_zero⟩
  choose C1 hC1 using fun ψ : DirichletCharacter ℂ q ↦
    norm_logDeriv_entireL_le (quadTwist ψ d) (h2 ψ) hδ hδ1
  choose C2 hC2 using fun ψ : DirichletCharacter ℂ q ↦
    norm_logDeriv_entireL_le ψ (h1 ψ) hδ hδ1
  refine ⟨∑ ψ, (C1 ψ + C2 ψ) + 1, fun z hz1 hz3 ↦ ?_⟩
  set X : ℝ := (1 + |z.im|) ^ (1 / 2 : ℝ) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith [abs_nonneg z.im]) (by norm_num)
  have hsum : ‖∑ ψ : DirichletCharacter ℂ q,
      (logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z)‖ ≤
        (∑ ψ, (C1 ψ + C2 ψ)) * X := by
    calc _ ≤ ∑ ψ : DirichletCharacter ℂ q,
          ‖logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z‖ := norm_sum_le _ _
      _ ≤ ∑ ψ : DirichletCharacter ℂ q, (C1 ψ + C2 ψ) * X := Finset.sum_le_sum fun ψ _ ↦ by
          calc _ ≤ ‖logDeriv (entireL (quadTwist ψ d)) z‖ + ‖logDeriv (entireL ψ) z‖ :=
                norm_sub_le _ _
            _ ≤ C1 ψ * X + C2 ψ * X := add_le_add (hC1 ψ z hz1 hz3) (hC2 ψ z hz1 hz3)
            _ = (C1 ψ + C2 ψ) * X := by ring
      _ = (∑ ψ, (C1 ψ + C2 ψ)) * X := by rw [Finset.sum_mul]
  have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hS0 : 0 ≤ ∑ ψ : DirichletCharacter ℂ q, (C1 ψ + C2 ψ) := by
    have := (norm_nonneg _).trans hsum
    exact nonneg_of_mul_nonneg_left this (by linarith)
  rw [logDerivMean, norm_div, Complex.norm_natCast]
  calc _ ≤ ‖∑ ψ : DirichletCharacter ℂ q,
          (logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) - 1‖ :=
        div_le_self (norm_nonneg _) hφ
    _ ≤ (∑ ψ, (C1 ψ + C2 ψ)) * X + 1 := by
        calc _ ≤ _ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ _ := by rw [norm_one]; linarith
    _ ≤ (∑ ψ, (C1 ψ + C2 ψ) + 1) * X := by nlinarith

end Mean

section Remainder

variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

/-- `c_q = re G_q(1)`. -/
abbrev cq : ℝ := (logDerivMean d q 1).re

/-- `h(x) = R_q(x) + c_q / x` for `x > 1`, and `0` for `x ≤ 1`. -/
def smoothRem : ℝ → ℂ :=
  Set.indicator (Ioi 1) fun x ↦ ((primeRemainder d q x + cq d q / x : ℝ) : ℂ)

lemma continuousOn_primeRemainder : ContinuousOn (primeRemainder d q) (Ioi 0) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  apply ContinuousAt.continuousWithinAt
  have hev : (fun z ↦ ∑ n ∈ Finset.Icc 1 (⌊x⌋₊ + 1),
      lambdaKResidueClass d q n * max (1 / (n : ℝ) - 1 / z) 0 -
        Real.log z / (q.totient : ℝ) - (logDerivMean d q 1).re) =ᶠ[𝓝 x] primeRemainder d q := by
    filter_upwards [Ioo_mem_nhds hx0 (lt_add_one x)] with z hz
    refine (primeRemainder_eq_sum_posPart hz.1 ?_).symm
    calc ⌊z⌋₊ ≤ ⌊x + 1⌋₊ := Nat.floor_le_floor hz.2.le
      _ = ⌊x⌋₊ + 1 := Nat.floor_add_one hx0.le
  refine ContinuousAt.congr ?_ hev
  fun_prop (disch := exact hx0.ne')

lemma abs_primeRemainder_le {x : ℝ} (hx : 1 ≤ x) :
    |primeRemainder d q x| ≤ (|cq d q| + 5) * x := by
  have h := abs_primeRemainder_exp_le d q (Real.log_nonneg hx)
  rwa [Real.exp_log (by linarith)] at h

lemma continuousAt_smoothRem {x : ℝ} (hx : 1 < x) : ContinuousAt (smoothRem d q) x := by
  have hev : (fun t : ℝ ↦ ((primeRemainder d q t + cq d q / t : ℝ) : ℂ)) =ᶠ[𝓝 x]
      smoothRem d q :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
      rw [smoothRem, Set.indicator_of_mem ht]
  refine ContinuousAt.congr ?_ hev
  have hR : ContinuousAt (primeRemainder d q) x :=
    (continuousOn_primeRemainder d q).continuousAt (Ioi_mem_nhds (by linarith))
  exact Complex.continuous_ofReal.continuousAt.comp
    (hR.add (continuousAt_const.div continuousAt_id (by linarith)))

lemma measurable_primeRemainder : Measurable (primeRemainder d q) := by
  fun_prop [primeRemainder, lambdaKSum]

lemma mellinConvergent_smoothRem : MellinConvergent (smoothRem d q) ((-2 : ℝ) : ℂ) := by
  unfold MellinConvergent smoothRem
  have heq : (fun t : ℝ ↦ (t : ℂ) ^ (((-2 : ℝ) : ℂ) - 1) •
      Set.indicator (Ioi 1) (fun x ↦ ((primeRemainder d q x + cq d q / x : ℝ) : ℂ)) t) =
      Set.indicator (Ioi 1) (fun t : ℝ ↦ (t : ℂ) ^ (((-2 : ℝ) : ℂ) - 1) •
        ((primeRemainder d q t + cq d q / t : ℝ) : ℂ)) := by
    ext t
    rw [Set.indicator_smul_apply]
  rw [heq, integrableOn_indicator_iff measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi zero_le_one)]
  set K : ℝ := 2 * |cq d q| + 5
  refine Integrable.mono' (g := fun t : ℝ ↦ K * t ^ (-2 : ℝ))
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul K) ?_ ?_
  · have hm := measurable_primeRemainder d q
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := by linarith
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
    have hre : (((-2 : ℝ) : ℂ) - 1).re = -3 := by norm_num
    rw [hre]
    have hR := abs_primeRemainder_le d q ht1.le
    have hc : |cq d q / t| ≤ |cq d q| := by
      rw [abs_div, abs_of_pos ht0]
      exact div_le_self (abs_nonneg _) ht1.le
    have hsum : |primeRemainder d q t + cq d q / t| ≤ K * t := by
      calc _ ≤ |primeRemainder d q t| + |cq d q / t| := abs_add_le _ _
        _ ≤ (|cq d q| + 5) * t + |cq d q| := add_le_add hR hc
        _ ≤ K * t := by nlinarith [abs_nonneg (cq d q)]
    have hpow : t ^ (-3 : ℝ) * t = t ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -3 + 1 by norm_num, Real.rpow_add ht0, Real.rpow_one]
    calc t ^ (-3 : ℝ) * |primeRemainder d q t + cq d q / t| ≤ t ^ (-3 : ℝ) * (K * t) := by
          gcongr
      _ = K * t ^ (-2 : ℝ) := by rw [← hpow]; ring

end Remainder

section Transform

variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

/-- `P(s) = c_q - G_q(1 - s)`. -/
def numer (s : ℂ) : ℂ := (cq d q : ℂ) - logDerivMean d q (1 - s)

/-- `H(s) = P(s) / (s (1 - s))`, with the removable singularity at `0` filled. -/
def Hfun (s : ℂ) : ℂ := dslope (numer d q) 0 s / (1 - s)

variable {d q}

lemma numer_zero (hd : d ≠ 2) (hcop : q.Coprime d) : numer d q 0 = 0 := by
  simp [numer, ofReal_re_logDerivMean_one hd hcop]

lemma Hfun_eq (hd : d ≠ 2) (hcop : q.Coprime d) {s : ℂ} (hs : s ≠ 0) :
    Hfun d q s = ((cq d q : ℂ) - logDerivMean d q (1 - s)) / (s * (1 - s)) := by
  rw [Hfun, dslope_of_ne _ hs, slope_def_field, numer_zero hd hcop, sub_zero, sub_zero, div_div]
  rfl

/-- The Mellin transform of `h = (R_q + c_q / x) 1_{x > 1}` is `H` in `re s < -1`. -/
lemma mellin_smoothRem (hd : d ≠ 2) (hcop : q.Coprime d) {s : ℂ} (hs : s.re < -1) :
    mellin (smoothRem d q) s = Hfun d q s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hs1 : (1 : ℂ) - s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hs2 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  set F : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) • ((primeRemainder d q t + cq d q / t : ℝ) : ℂ)
    with hF
  have h1 : mellin (smoothRem d q) s = ∫ t in Ioi 1, F t := by
    rw [mellin]
    have h : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • smoothRem d q t = Set.indicator (Ioi 1) F t := by
      intro t
      rw [smoothRem, hF]
      exact (Set.indicator_smul_apply (Ioi 1) (fun t : ℝ ↦ (t : ℂ) ^ (s - 1))
        (fun x : ℝ ↦ ((primeRemainder d q x + cq d q / x : ℝ) : ℂ)) t).symm
    simp_rw [h]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi zero_le_one)]
  have h2 : ∫ t in Ioi 1, F t = ∫ v in Ioi 0, Real.exp v • F (Real.exp v) := by
    rw [integral_comp_exp_Ioi F 0, Real.exp_zero]
  have h3 : ∀ v : ℝ, Real.exp v • F (Real.exp v) =
      (primeRemainder d q (Real.exp v) : ℂ) * Complex.exp ((1 - (1 - s)) * v) +
        (cq d q : ℂ) * Complex.exp ((s - 1) * v) := by
    intro v
    have hev : ((Real.exp v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    have hcp : ((Real.exp v : ℝ) : ℂ) ^ (s - 1) = Complex.exp ((s - 1) * v) := by
      rw [Complex.cpow_def_of_ne_zero hev, ← Complex.ofReal_log (Real.exp_pos v).le,
        Real.log_exp, mul_comm]
    have e1 : ((Real.exp v : ℝ) : ℂ) * Complex.exp ((s - 1) * v) =
        Complex.exp ((1 - (1 - s)) * v) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      ring
    have hinv : ((Real.exp v : ℝ) : ℂ) * ((Real.exp v : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hev
    simp only [hF, Complex.real_smul, hcp, Complex.ofReal_add, Complex.ofReal_div]
    linear_combination ((primeRemainder d q (Real.exp v) : ℝ) : ℂ) * e1 +
      (Complex.exp ((s - 1) * v) * (cq d q : ℂ)) * hinv
  have hA : IntegrableOn (fun v : ℝ ↦
      (primeRemainder d q (Real.exp v) : ℂ) * Complex.exp ((1 - (1 - s)) * v)) (Ioi 0) :=
    New.integrableOn_laplace_of_abs_le (E := fun v ↦ primeRemainder d q (Real.exp v))
      ((measurable_primeRemainder d q).comp Real.measurable_exp)
      (fun v hv ↦ abs_primeRemainder_exp_le d q hv) (by simp; linarith)
  have hB : IntegrableOn (fun v : ℝ ↦ (cq d q : ℂ) * Complex.exp ((s - 1) * v)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0).const_mul _
  rw [h1, h2]
  simp_rw [h3]
  rw [integral_add hA hB, integral_primeRemainder hd hcop (by simp; linarith),
    integral_const_mul, integral_exp_mul_complex_Ioi (by simp; linarith) 0, Hfun_eq hd hcop hs0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  have hs3 : (1 : ℂ) - s - 1 = -s := by ring
  rw [hs3]
  field_simp
  ring

variable (d q) in
lemma differentiableOn_Hfun
    (hG : ∀ z : ℂ, 1 / 2 < z.re → DifferentiableAt ℂ (logDerivMean d q) z) :
    DifferentiableOn ℂ (Hfun d q) {s : ℂ | s.re < 1 / 2} := by
  have hU : IsOpen {s : ℂ | s.re < 1 / 2} := isOpen_lt Complex.continuous_re continuous_const
  have hnum : DifferentiableOn ℂ (numer d q) {s : ℂ | s.re < 1 / 2} := by
    intro s hs
    have hs' : 1 / 2 < (1 - s).re := by
      change s.re < 1 / 2 at hs
      simp only [sub_re, one_re]
      linarith
    apply DifferentiableAt.differentiableWithinAt
    unfold numer
    exact (differentiableAt_const _).sub
      ((hG _ hs').comp s ((differentiableAt_const _).sub differentiableAt_id))
  have hds : DifferentiableOn ℂ (dslope (numer d q) 0) {s : ℂ | s.re < 1 / 2} :=
    (Complex.differentiableOn_dslope (hU.mem_nhds (by simp))).2 hnum
  refine hds.div ((differentiableOn_const _).sub differentiableOn_id) fun s hs h ↦ ?_
  have := congrArg Complex.re h
  change s.re < 1 / 2 at hs
  simp at this
  linarith

/-- `‖H(s)‖ ≤ (|c_q| + C (1 + |im s|)^{1/2}) / (‖s‖ ‖1 - s‖)` in `-2 ≤ re s ≤ b`, `s ≠ 0`. -/
lemma norm_Hfun_le (hd : d ≠ 2) (hcop : q.Coprime d) {b C : ℝ}
    (hC : ∀ z : ℂ, 1 / 2 + (1 / 2 - b) ≤ z.re → z.re ≤ 3 →
      ‖logDerivMean d q z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 : ℝ))
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : -2 ≤ s.re) (hs2 : s.re ≤ b) :
    ‖Hfun d q s‖ ≤ (|cq d q| + C * (1 + |s.im|) ^ (1 / 2 : ℝ)) / (‖s‖ * ‖1 - s‖) := by
  rw [Hfun_eq hd hcop hs0, norm_div, norm_mul]
  gcongr
  calc ‖(cq d q : ℂ) - logDerivMean d q (1 - s)‖ ≤
        ‖(cq d q : ℂ)‖ + ‖logDerivMean d q (1 - s)‖ := norm_sub_le _ _
    _ ≤ |cq d q| + C * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h := hC (1 - s) (by simp; linarith) (by simp; linarith)
      have him : |(1 - s).im| = |s.im| := by simp
      rw [him] at h
      linarith

end Transform

/-- Shifting a vertical line of integration across a strip where `F` is holomorphic and
`‖F (u + τ i)‖ ≤ K / |τ|` for `|τ| ≥ 1`. -/
lemma integral_vertical_eq {F : ℂ → ℂ} {σ₁ σ₂ K : ℝ} (hσ : σ₁ ≤ σ₂)
    (hc : ContinuousOn F {s : ℂ | s.re ∈ Icc σ₁ σ₂})
    (hd : DifferentiableOn ℂ F {s : ℂ | s.re ∈ Ioo σ₁ σ₂})
    (h₁ : Integrable fun y : ℝ ↦ F (σ₁ + y * I))
    (h₂ : Integrable fun y : ℝ ↦ F (σ₂ + y * I))
    (hdec : ∀ u ∈ Icc σ₁ σ₂, ∀ τ : ℝ, 1 ≤ |τ| → ‖F (u + τ * I)‖ ≤ K / |τ|) :
    ∫ y : ℝ, F (σ₁ + y * I) = ∫ y : ℝ, F (σ₂ + y * I) := by
  set V₁ : ℝ → ℂ := fun T ↦ ∫ y in (-T)..T, F (σ₁ + y * I) with hV₁
  set V₂ : ℝ → ℂ := fun T ↦ ∫ y in (-T)..T, F (σ₂ + y * I) with hV₂
  have hlim₁ : Tendsto V₁ atTop (𝓝 (∫ y : ℝ, F (σ₁ + y * I))) :=
    intervalIntegral_tendsto_integral h₁ tendsto_neg_atTop_atBot tendsto_id
  have hlim₂ : Tendsto V₂ atTop (𝓝 (∫ y : ℝ, F (σ₂ + y * I))) :=
    intervalIntegral_tendsto_integral h₂ tendsto_neg_atTop_atBot tendsto_id
  have hbd : ∀ T : ℝ, 1 ≤ T → ‖V₂ T - V₁ T‖ ≤ 2 * (K * (σ₂ - σ₁)) / T := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have e1 : ((σ₁ : ℂ) - T * I).re = σ₁ := by simp
    have e2 : ((σ₁ : ℂ) - T * I).im = -T := by simp
    have e3 : ((σ₂ : ℂ) + T * I).re = σ₂ := by simp
    have e4 : ((σ₂ : ℂ) + T * I).im = T := by simp
    have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
      ((σ₁ : ℂ) - T * I) ((σ₂ : ℂ) + T * I)
      (hc.mono fun s hs ↦ by
        rw [mem_reProdIm, e1, e3, uIcc_of_le hσ] at hs
        exact hs.1)
      (hd.mono fun s hs ↦ by
        rw [mem_reProdIm, e1, e3, min_eq_left hσ, max_eq_right hσ] at hs
        exact hs.1)
    rw [e1, e2, e3, e4] at hrect
    have hkey : V₂ T - V₁ T = -I * ((∫ x : ℝ in σ₁..σ₂, F (x + T * I)) -
        ∫ x : ℝ in σ₁..σ₂, F (x + ((-T : ℝ) : ℂ) * I)) := by
      simp only [hV₁, hV₂]
      rw [smul_eq_mul, smul_eq_mul] at hrect
      linear_combination (-I) * hrect + ((∫ y in (-T)..T, F (σ₂ + y * I)) -
        ∫ y in (-T)..T, F (σ₁ + y * I)) * Complex.I_sq
    have hH : ∀ τ : ℝ, |τ| = T → ‖∫ x : ℝ in σ₁..σ₂, F (x + τ * I)‖ ≤ K / T * (σ₂ - σ₁) := by
      intro τ hτ
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := σ₂)
        (C := K / T) (f := fun x : ℝ ↦ F (x + τ * I)) (fun x hx ↦ by
          rw [uIoc_of_le hσ] at hx
          have := hdec x ⟨hx.1.le, hx.2⟩ τ (by linarith)
          rwa [hτ] at this)
      rwa [abs_of_nonneg (by linarith)] at this
    rw [hkey, norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc _ ≤ ‖∫ x : ℝ in σ₁..σ₂, F (x + T * I)‖ +
          ‖∫ x : ℝ in σ₁..σ₂, F (x + ((-T : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
      _ ≤ K / T * (σ₂ - σ₁) + K / T * (σ₂ - σ₁) :=
          add_le_add (hH T (abs_of_pos hT0)) (hH (-T) (by rw [abs_neg, abs_of_pos hT0]))
      _ = 2 * (K * (σ₂ - σ₁)) / T := by ring
  have hzero : Tendsto (fun T ↦ V₂ T - V₁ T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ ↦ 2 * (K * (σ₂ - σ₁)) / T) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact hbd T hT
  have h := tendsto_nhds_unique (hlim₂.sub hlim₁) hzero
  exact (sub_eq_zero.1 h).symm

section Assembly

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

/-- On a vertical line `re s = σ ∈ [-2, b]`, `σ ≠ 0`, `H` is integrable: it is
`O((1 + |im s|)^{-3/2})`. -/
lemma integrable_Hfun_vertical (hd : d ≠ 2) (hcop : q.Coprime d)
    (hG : ∀ z : ℂ, 1 / 2 < z.re → DifferentiableAt ℂ (logDerivMean d q) z)
    {b C : ℝ} (hb : b < 1 / 2)
    (hC : ∀ z : ℂ, 1 / 2 + (1 / 2 - b) ≤ z.re → z.re ≤ 3 →
      ‖logDerivMean d q z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 : ℝ))
    {σ : ℝ} (hσ0 : σ ≠ 0) (hσ1 : -2 ≤ σ) (hσ2 : σ ≤ b) :
    Integrable fun y : ℝ ↦ Hfun d q (σ + y * I) := by
  set κ : ℝ := min (|σ| * |1 - σ|) 1 with hκ
  have hσ1' : 1 - σ ≠ 0 := by
    intro h
    linarith
  have hκ0 : 0 < κ := lt_min (by positivity) one_pos
  set K1 : ℝ := 4 * (|cq d q| + |C|) / κ with hK1
  have hcont : Continuous fun y : ℝ ↦ Hfun d q (σ + y * I) :=
    (differentiableOn_Hfun d q hG).continuousOn.comp_continuous (by fun_prop)
      (fun y ↦ by
        change ((σ : ℂ) + y * I).re < 1 / 2
        simp
        linarith)
  refine Integrable.mono' (g := fun y : ℝ ↦ K1 * (1 + ‖y‖) ^ (-(3 / 2 : ℝ)))
    ((integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)).const_mul K1)
    hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  set s : ℂ := σ + y * I with hs
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre, zero_re] at this
    exact hσ0 this
  have hb1 := norm_Hfun_le hd hcop hC hs0 (by rw [hsre]; exact hσ1) (by rw [hsre]; exact hσ2)
  rw [hsim] at hb1
  have hn1 : |σ| ≤ ‖s‖ := by rw [← hsre]; exact Complex.abs_re_le_norm s
  have hn2 : |y| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
  have hn3 : |1 - σ| ≤ ‖1 - s‖ := by
    have := Complex.abs_re_le_norm (1 - s)
    simpa [hsre] using this
  have hn4 : |y| ≤ ‖1 - s‖ := by
    have := Complex.abs_im_le_norm (1 - s)
    simpa [hsim] using this
  have hden : κ * (1 + y ^ 2) / 2 ≤ ‖s‖ * ‖1 - s‖ := by
    have h1 : |σ| * |1 - σ| ≤ ‖s‖ * ‖1 - s‖ := mul_le_mul hn1 hn3 (abs_nonneg _) (norm_nonneg _)
    have h2 : y ^ 2 ≤ ‖s‖ * ‖1 - s‖ := by
      have := mul_le_mul hn2 hn4 (abs_nonneg _) (norm_nonneg _)
      nlinarith [abs_mul_abs_self y]
    have h3 : κ ≤ |σ| * |1 - σ| := min_le_left _ _
    have h4 : κ ≤ 1 := min_le_right _ _
    have h5 : κ * y ^ 2 ≤ y ^ 2 := mul_le_of_le_one_left (sq_nonneg y) h4
    linarith
  set X : ℝ := (1 + |y|) ^ (1 / 2 : ℝ) with hXdef
  set Y : ℝ := (1 + |y|) ^ (-(3 / 2 : ℝ)) with hYdef
  have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith [abs_nonneg y]) (by norm_num)
  have hY0 : 0 ≤ Y := by positivity
  have hXY : X = (1 + |y|) ^ 2 * Y := by
    rw [hXdef, hYdef, ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    norm_num
  have hsq : (1 + |y|) ^ 2 ≤ 2 * (1 + y ^ 2) := by
    nlinarith [sq_abs y, abs_nonneg y, sq_nonneg (|y| - 1)]
  have hnum : |cq d q| + C * X ≤ (|cq d q| + |C|) * X := by
    nlinarith [abs_nonneg (cq d q), le_abs_self C]
  have hpos : 0 < κ * (1 + y ^ 2) / 2 := by positivity
  rw [Real.norm_eq_abs]
  calc ‖Hfun d q s‖ ≤ (|cq d q| + C * X) / (‖s‖ * ‖1 - s‖) := hb1
    _ ≤ ((|cq d q| + |C|) * X) / (κ * (1 + y ^ 2) / 2) :=
        div_le_div₀ (by positivity) hnum hpos hden
    _ = 2 * (|cq d q| + |C|) / (κ * (1 + y ^ 2)) * X := by
        field_simp
    _ ≤ 2 * (|cq d q| + |C|) / (κ * (1 + y ^ 2)) * (2 * (1 + y ^ 2) * Y) := by
        gcongr
        rw [hXY]
        exact mul_le_mul_of_nonneg_right hsq hY0
    _ = K1 * Y := by
        rw [hK1]
        field_simp
        ring

/-- If `f` is integrable on `ℝ`, so is `y ↦ x^{-(σ + y i)} f(y)` for `x > 0`. -/
lemma integrable_cpow_smul {x σ : ℝ} (hx : 0 < x) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable fun y : ℝ ↦ (x : ℂ) ^ (-((σ : ℂ) + y * I)) • f y := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine (hf.norm.const_mul (x ^ (-σ))).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · have hc : Continuous fun y : ℝ ↦ (x : ℂ) ^ (-((σ : ℂ) + y * I)) :=
      (by fun_prop : Continuous fun y : ℝ ↦ -((σ : ℂ) + y * I)).const_cpow (Or.inl hxC)
    exact hc.aestronglyMeasurable.smul hf.aestronglyMeasurable
  · rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp

/-- The core estimate: if `G_q` is holomorphic in `re s > 1/2` with
`‖G_q(z)‖ ≤ C (1 + |im z|)^{1/2}` for `1 - b ≤ re z ≤ 3`, then `R_q(x) ≤ K x^{-b}` for `x > 1`. -/
theorem primeRemainder_le_rpow (hd : d ≠ 2) (hcop : q.Coprime d)
    (hG : ∀ z : ℂ, 1 / 2 < z.re → DifferentiableAt ℂ (logDerivMean d q) z)
    {b C : ℝ} (hb0 : 0 < b) (hb : b < 1 / 2)
    (hC : ∀ z : ℂ, 1 / 2 + (1 / 2 - b) ≤ z.re → z.re ≤ 3 →
      ‖logDerivMean d q z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 : ℝ)) :
    ∃ K : ℝ, ∀ x : ℝ, 1 < x → primeRemainder d q x ≤ K * x ^ (-b) := by
  have hIb : Integrable fun y : ℝ ↦ Hfun d q (b + y * I) :=
    integrable_Hfun_vertical hd hcop hG hb hC hb0.ne' (by linarith) le_rfl
  have hI2 : Integrable fun y : ℝ ↦ Hfun d q ((-2 : ℝ) + y * I) :=
    integrable_Hfun_vertical hd hcop hG hb hC (by norm_num) le_rfl (by linarith)
  set K0 : ℝ := 1 / (2 * Real.pi) * ∫ y : ℝ, ‖Hfun d q (b + y * I)‖ with hK0
  refine ⟨K0 + |cq d q|, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  -- inversion on `re s = -2`
  have hline : ∀ y : ℝ, mellin (smoothRem d q) ((-2 : ℝ) + y * I) = Hfun d q ((-2 : ℝ) + y * I) :=
    fun y ↦ mellin_smoothRem hd hcop (by simp)
  have hvert : Complex.VerticalIntegrable (mellin (smoothRem d q)) (-2) := by
    unfold Complex.VerticalIntegrable
    exact hI2.congr (Eventually.of_forall fun y ↦ (hline y).symm)
  have hinv := mellinInv_mellin_eq (-2) (smoothRem d q) hx0 (mellinConvergent_smoothRem d q) hvert
    (continuousAt_smoothRem d q hx)
  set F : ℂ → ℂ := fun s ↦ (x : ℂ) ^ (-s) • Hfun d q s with hF
  have hinv2 : (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, F ((-2 : ℝ) + y * I) = smoothRem d q x := by
    rw [← hinv, mellinInv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [hF]
    rw [hline y]
  -- shift to `re s = b`
  have hHc : ContinuousOn (Hfun d q) {s : ℂ | s.re ∈ Icc (-2) b} :=
    (differentiableOn_Hfun d q hG).continuousOn.mono fun s hs ↦ by
      change s.re < 1 / 2
      exact lt_of_le_of_lt hs.2 hb
  have hHd : DifferentiableOn ℂ (Hfun d q) {s : ℂ | s.re ∈ Ioo (-2) b} :=
    (differentiableOn_Hfun d q hG).mono fun s hs ↦ by
      change s.re < 1 / 2
      exact lt_trans hs.2 hb
  have hcpow : Continuous fun s : ℂ ↦ (x : ℂ) ^ (-s) := continuous_neg.const_cpow (Or.inl hxC)
  have hshift : ∫ y : ℝ, F ((-2 : ℝ) + y * I) = ∫ y : ℝ, F (b + y * I) := by
    refine integral_vertical_eq (K := x ^ (2 : ℝ) * (|cq d q| + 2 * |C|)) (by linarith)
      (hcpow.continuousOn.smul hHc)
      (fun s hs ↦ ((differentiableAt_neg_iff.2 differentiableAt_id).const_cpow
        (Or.inl hxC)).differentiableWithinAt.smul (hHd s hs))
      (integrable_cpow_smul hx0 hI2) (integrable_cpow_smul hx0 hIb) ?_
    intro u hu τ hτ
    set s : ℂ := u + τ * I with hs
    have hsre : s.re = u := by simp [s]
    have hsim : s.im = τ := by simp [s]
    have hτ0 : 0 < |τ| := by linarith
    have hs0 : s ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      rw [hsim, zero_im] at this
      rw [this, abs_zero] at hτ0
      exact lt_irrefl _ hτ0
    have hb1 := norm_Hfun_le hd hcop hC hs0 (by rw [hsre]; exact hu.1) (by rw [hsre]; exact hu.2)
    rw [hsim] at hb1
    have hn2 : |τ| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
    have hn4 : |τ| ≤ ‖1 - s‖ := by
      have := Complex.abs_im_le_norm (1 - s)
      simpa [hsim] using this
    have hden : |τ| * |τ| ≤ ‖s‖ * ‖1 - s‖ := mul_le_mul hn2 hn4 (abs_nonneg _) (norm_nonneg _)
    set X : ℝ := (1 + |τ|) ^ (1 / 2 : ℝ) with hXdef
    have hX0 : 0 ≤ X := by positivity
    have hX : X ≤ 2 * |τ| := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 1 + |τ|) (y := 1 / 2) (z := 1)
        (by linarith [abs_nonneg τ]) (by norm_num)
      rw [Real.rpow_one] at this
      linarith
    have hnum : |cq d q| + C * X ≤ (|cq d q| + 2 * |C|) * |τ| := by
      have h1 : C * X ≤ |C| * X := mul_le_mul_of_nonneg_right (le_abs_self C) hX0
      have h2 : |C| * X ≤ |C| * (2 * |τ|) := mul_le_mul_of_nonneg_left hX (abs_nonneg C)
      have h3 : |cq d q| ≤ |cq d q| * |τ| := le_mul_of_one_le_right (abs_nonneg _) hτ
      nlinarith
    have hH : ‖Hfun d q s‖ ≤ (|cq d q| + 2 * |C|) / |τ| := by
      calc ‖Hfun d q s‖ ≤ (|cq d q| + C * X) / (‖s‖ * ‖1 - s‖) := hb1
        _ ≤ ((|cq d q| + 2 * |C|) * |τ|) / (|τ| * |τ|) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (|cq d q| + 2 * |C|) / |τ| := by
            field_simp
    have hxu : x ^ (-u) ≤ x ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith [hu.1])
    simp only [hF]
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, neg_re, hsre]
    calc x ^ (-u) * ‖Hfun d q s‖ ≤ x ^ (2 : ℝ) * ((|cq d q| + 2 * |C|) / |τ|) :=
          mul_le_mul hxu hH (norm_nonneg _) (by positivity)
      _ = x ^ (2 : ℝ) * (|cq d q| + 2 * |C|) / |τ| := by ring
  -- the bound on `re s = b`
  have hnorm : ‖smoothRem d q x‖ ≤ K0 * x ^ (-b) := by
    rw [← hinv2, hshift, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hF' : ∀ y : ℝ, ‖F (b + y * I)‖ = x ^ (-b) * ‖Hfun d q (b + y * I)‖ := by
      intro y
      simp only [hF]
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
    calc 1 / (2 * Real.pi) * ‖∫ y : ℝ, F (b + y * I)‖ ≤
          1 / (2 * Real.pi) * ∫ y : ℝ, ‖F (b + y * I)‖ := by
          gcongr
          exact norm_integral_le_integral_norm _
      _ = 1 / (2 * Real.pi) * (x ^ (-b) * ∫ y : ℝ, ‖Hfun d q (b + y * I)‖) := by
          simp_rw [hF']
          rw [integral_const_mul]
      _ = K0 * x ^ (-b) := by rw [hK0]; ring
  have hval : smoothRem d q x = ((primeRemainder d q x + cq d q / x : ℝ) : ℂ) := by
    rw [smoothRem, Set.indicator_of_mem (show x ∈ Ioi 1 from hx)]
  have hre : primeRemainder d q x + cq d q / x ≤ K0 * x ^ (-b) := by
    have := Complex.re_le_norm (smoothRem d q x)
    rw [hval, Complex.ofReal_re] at this
    rw [hval] at hnorm
    linarith
  have hinvx : x⁻¹ ≤ x ^ (-b) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hcx : -(cq d q / x) ≤ |cq d q| * x ^ (-b) := by
    rw [div_eq_mul_inv]
    calc -(cq d q * x⁻¹) ≤ |cq d q| * x⁻¹ := by
          rw [← neg_mul]
          exact mul_le_mul_of_nonneg_right (neg_le_abs _) (by positivity)
      _ ≤ |cq d q| * x ^ (-b) := mul_le_mul_of_nonneg_left hinvx (abs_nonneg _)
  linarith

end Assembly

/-- The statement of Q15 is, by definition, the same statement about the Q20 functions
`New.entireL` and `New.quadTwist`: its local `chiK`, `quadTwist` and `entireL` are verbatim
copies. -/
lemma zeroFreeHalfPlane_iff (β : ℝ) : AegisOmega.ZeroFree.ZeroFreeHalfPlane β ↔
    ((∀ ψ : DirichletCharacter ℂ 18480, ∀ s : ℂ, β < s.re → entireL ψ s ≠ 0) ∧
      ∀ (d : ℕ) [Fact d.Prime], d % 18480 = 9239 →
        ∀ s : ℂ, β < s.re → ∀ ψ : DirichletCharacter ℂ 18480, entireL (quadTwist ψ d) s ≠ 0) :=
  Iff.rfl

/-- **Half-plane to samples.** No zeros of the `L`-functions of the family in `re s > 1/2`
(the statement of Q15 at `β = 1/2`) gives `SampleInput`. -/
theorem sampleInput_of_zeroFreeHalfPlane (h : AegisOmega.ZeroFree.ZeroFreeHalfPlane (1 / 2)) :
    AegisOmega.Discrete.Lift.SampleInput := by
  obtain ⟨h1, hfam⟩ := (zeroFreeHalfPlane_iff _).1 h
  intro d _ hd β hβ1 hβ2
  obtain ⟨h8, hcop⟩ := AegisOmega.Discrete.Lift.residue_class hd
  have hd2 : d ≠ 2 := by omega
  have h2 : ∀ ψ : DirichletCharacter ℂ 18480, ∀ s : ℂ, 1 / 2 < s.re →
      entireL (quadTwist ψ d) s ≠ 0 := fun ψ s hs ↦ hfam d hd s hs ψ
  have hG : ∀ z : ℂ, 1 / 2 < z.re → DifferentiableAt ℂ (logDerivMean d 18480) z :=
    fun z hz ↦ differentiableAt_logDerivMean (fun ψ ↦ h1 ψ z hz) (fun ψ ↦ h2 ψ z hz)
  obtain ⟨C, hC⟩ := norm_logDerivMean_le (d := d) (q := 18480) h1 h2 (δ := 1 / 2 - (1 - β))
    (by linarith) (by linarith)
  obtain ⟨K, hK⟩ := primeRemainder_le_rpow hd2 hcop hG (b := 1 - β) (by linarith)
    (by linarith) hC
  set A : ℝ := 2 * |K| + |AegisOmega.Discrete.Lift.centre d 18480| +
    AegisOmega.Discrete.Lift.density 18480 with hA
  have hdens := AegisOmega.Discrete.Lift.density_pos 18480
  refine ⟨A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  refine ⟨r ^ 4, le_rfl, Nat.pow_le_pow_left (by omega) 4, ?_⟩
  have hn : (1 : ℝ) ≤ ((r ^ 4 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  set n : ℝ := ((r ^ 4 : ℕ) : ℝ) with hn_def
  have hvol := (AegisOmega.Discrete.Lift.node_interval d 18480 (r ^ 4)).2
  rw [← hn_def] at hvol
  have hR := hK (n + 1) (by linarith)
  have hpow : (n + 1) * (n + 1) ^ (-(1 - β)) = (n + 1) ^ β := by
    rw [show β = 1 + (-(1 - β)) by ring, Real.rpow_add (by linarith), Real.rpow_one]
    ring_nf
  have hnb : 1 ≤ n ^ β := Real.one_le_rpow hn (by linarith)
  have h2b : (2 : ℝ) ^ β ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) (y := β) (z := 1) (by norm_num) hβ2.le
    rwa [Real.rpow_one] at this
  have hup : (n + 1) ^ β ≤ 2 * n ^ β := by
    calc (n + 1) ^ β ≤ (2 * n) ^ β := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ = 2 ^ β * n ^ β := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * n ^ β := by gcongr
  have hmain : (n + 1) * primeRemainder d 18480 (n + 1) ≤
      |K| * (2 * n ^ β) := by
    calc (n + 1) * primeRemainder d 18480 (n + 1) ≤
          (n + 1) * (K * (n + 1) ^ (-(1 - β))) := by gcongr
      _ = K * (n + 1) ^ β := by rw [← hpow]; ring
      _ ≤ |K| * (n + 1) ^ β := by gcongr; exact le_abs_self K
      _ ≤ |K| * (2 * n ^ β) := by gcongr
  have hcen : AegisOmega.Discrete.Lift.centre d 18480 ≤
      |AegisOmega.Discrete.Lift.centre d 18480| * n ^ β := by
    calc _ ≤ |AegisOmega.Discrete.Lift.centre d 18480| := le_abs_self _
      _ ≤ _ := le_mul_of_one_le_right (abs_nonneg _) hnb
  have hden : AegisOmega.Discrete.Lift.density 18480 ≤
      AegisOmega.Discrete.Lift.density 18480 * n ^ β :=
    le_mul_of_one_le_right hdens.le hnb
  rw [hA]
  nlinarith

end AegisOmega.ZeroFreeSample

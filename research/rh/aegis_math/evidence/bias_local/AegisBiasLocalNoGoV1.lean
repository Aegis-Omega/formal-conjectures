import Mathlib

/-!
# The Bias recurrence step does not localize to the windows `[r⁴, (r+1)⁴]`

The definitions `moment`, `Growth`, `Regular`, `weight`, `acc`, `tilted`, `Good` and
`BoundedStep` are copied verbatim from `AegisBiasGrowthV1`, `AegisBiasRegularV1`,
`AegisBiasEnvelopeV1` and `AegisBiasSmoothV1` (Drive `AEGIS-Bagua-Bias-2712.zip`).
There `Good.recurrence` proves, from `Good α c g`, `0 < α < 1`, `α < ε`, `BoundedStep g`
and `|c n| ≤ B`, that `∃ᶠ n, |acc c n - g n| < n ^ ε`.

`no_local_recurrence` shows that the same hypotheses do not give a point in every window:
for `c = 0` and the model `g x = -Re (x ^ (a + i))`, `ε < a < 1`, all hypotheses hold
(the Mellin moment has its only singularities at the non-real points `-(a - α) ± i`),
but `acc c n - g n = n ^ a cos (log n)` exceeds `C n ^ ε` at every point of infinitely
many windows. `not_windowed_recurrence` states the consequence: no windowed version of
`Good.recurrence` holds. Analyticity of the moment at the real points alone cannot
give the window condition of `Corners`.
-/

noncomputable section
namespace AegisOmega.Bias.Local
open Complex Filter Set Topology MeasureTheory
open scoped ComplexConjugate

/-! ### Verbatim copies of the Bias definitions -/

def moment (f : ℝ → ℝ) (z : ℂ) :=
  ∫ u in Ioi (0:ℝ), (f u:ℂ) * cexp (z*u)

structure Growth (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |f t| ≤ C*Real.exp (2*t)

def Regular (f : ℝ → ℝ) : Prop := Growth f ∧ ∃ F : ℂ → ℂ,
    (∀ x : ℝ, x < 0 → AnalyticAt ℂ F (x:ℂ)) ∧
    (∀ z : ℂ, z.re < -2 → F z = moment f z)

def weight (α x : ℝ) := Real.log x * x^(-α)
def acc (c : ℕ → ℝ) (x : ℝ) := ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n
def tilted (α : ℝ) (c : ℕ → ℝ) (x : ℝ) :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, weight α n * c n

def Good (α : ℝ) (c : ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ G d : ℝ → ℝ,
    (∀ᶠ x in atTop, HasDerivAt g (d x) x ∧ HasDerivAt G (weight α x * d x) x) ∧
    Regular (fun t => tilted α c (Real.exp t) - G (Real.exp t))

def BoundedStep (g : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∀ y, x ≤ y → y ≤ x + 1 → |g y - g x| ≤ C

/-! ### Laplace transform of `(A u + B) e^{w u}` -/

lemma affine_exp_bound {w : ℂ} (hw : w.re < 0) (P Q : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖(P * u + Q) * cexp (w * u)‖ ≤
      (‖P‖ * (2 / -w.re) + ‖Q‖) * Real.exp (-(-w.re / 2) * u) := by
  set σ := -w.re with hσdef
  have hσ : 0 < σ := by linarith
  have hre : (w * (u:ℂ)).re = -σ * u := by simp [Complex.mul_re, hσdef]
  rw [norm_mul, Complex.norm_exp, hre]
  have hPQ : ‖P * u + Q‖ ≤ ‖P‖ * u + ‖Q‖ := by
    calc ‖P * u + Q‖ ≤ ‖P * u‖ + ‖Q‖ := norm_add_le _ _
      _ = ‖P‖ * u + ‖Q‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu]
  have he1 : Real.exp (-σ * u) = Real.exp (-(σ/2) * u) * Real.exp (-(σ/2) * u) := by
    rw [← Real.exp_add]; ring_nf
  have hkey : u * Real.exp (-(σ/2) * u) ≤ 2 / σ := by
    have h := Real.add_one_le_exp (σ / 2 * u)
    have hpos := Real.exp_pos (σ / 2 * u)
    have hu' : u ≤ 2 / σ * Real.exp (σ / 2 * u) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; nlinarith
    calc u * Real.exp (-(σ/2) * u)
        ≤ 2 / σ * Real.exp (σ / 2 * u) * Real.exp (-(σ/2) * u) := by gcongr
      _ = 2 / σ := by rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hle : Real.exp (-(σ/2) * u) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  calc ‖P * u + Q‖ * Real.exp (-σ * u) ≤ (‖P‖ * u + ‖Q‖) * Real.exp (-σ * u) := by gcongr
    _ = ‖P‖ * (u * Real.exp (-(σ/2) * u)) * Real.exp (-(σ/2) * u)
          + ‖Q‖ * Real.exp (-(σ/2) * u) * Real.exp (-(σ/2) * u) := by rw [he1]; ring
    _ ≤ ‖P‖ * (2 / σ) * Real.exp (-(σ/2) * u) + ‖Q‖ * 1 * Real.exp (-(σ/2) * u) := by
          gcongr
    _ = (‖P‖ * (2 / σ) + ‖Q‖) * Real.exp (-(σ / 2) * u) := by ring

lemma integrableOn_affine_exp {w : ℂ} (hw : w.re < 0) (P Q : ℂ) :
    IntegrableOn (fun u : ℝ => (P * u + Q) * cexp (w * u)) (Ioi 0) := by
  have hint : IntegrableOn (fun u : ℝ => (‖P‖ * (2 / -w.re) + ‖Q‖) *
      Real.exp (-(-w.re / 2) * u)) (Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (by linarith) 0) _
  refine Integrable.mono' hint
    (by fun_prop : Continuous fun u : ℝ => (P * u + Q) * cexp (w * u)).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
  exact affine_exp_bound hw P Q (le_of_lt hu)

lemma laplace_affine {w : ℂ} (hw : w.re < 0) (A B : ℂ) :
    ∫ u in Ioi (0:ℝ), (A * u + B) * cexp (w * u) = A / w ^ 2 - B / w := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => (A / w * u + (B / w - A / w ^ 2)) *
      cexp (w * u)) ((A * x + B) * cexp (w * x)) x := by
    intro x
    have hlin : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h1 : HasDerivAt (fun u : ℝ => A / w * (u:ℂ) + (B / w - A / w ^ 2)) (A / w) x := by
      simpa using (hlin.const_mul (A / w)).add_const (B / w - A / w ^ 2)
    have h2 : HasDerivAt (fun u : ℝ => cexp (w * u)) (cexp (w * x) * w) x := by
      simpa using (hlin.const_mul w).cexp
    have hw1 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
    refine (h1.mul h2).congr_deriv ?_
    linear_combination ((A * (x:ℂ) + B) * cexp (w * x) - A * cexp (w * x) / w) * hw1
  have hcont : ContinuousWithinAt (fun u : ℝ => (A / w * u + (B / w - A / w ^ 2)) *
      cexp (w * u)) (Ici 0) 0 := (hderiv 0).continuousAt.continuousWithinAt
  have hint := integrableOn_affine_exp hw A B
  have hlim : Tendsto (fun u : ℝ => (A / w * u + (B / w - A / w ^ 2)) *
      cexp (w * u)) atTop (𝓝 0) := by
    have hb : Tendsto (fun u : ℝ => (‖A / w‖ * (2 / -w.re) + ‖B / w - A / w ^ 2‖) *
        Real.exp (-(-w.re / 2) * u)) atTop (𝓝 0) := by
      have : Tendsto (fun u : ℝ => Real.exp (-(-w.re / 2) * u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using this.const_mul (‖A / w‖ * (2 / -w.re) + ‖B / w - A / w ^ 2‖)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 0] with u hu
    exact affine_exp_bound hw _ _ hu
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun x _ => hderiv x) hint hlim]
  simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.exp_zero, mul_one]
  ring

/-! ### The model -/

/-- The exponent `a + i`. -/
def ex (a : ℝ) : ℂ := (a : ℂ) + I

/-- The model `g x = -Re (x ^ (a + i))`. -/
def model (a : ℝ) (x : ℝ) : ℝ := (-((x : ℂ) ^ ex a)).re

/-- Its derivative. -/
def slope (a : ℝ) (x : ℝ) : ℝ := (-(ex a * (x : ℂ) ^ (ex a - 1))).re

/-- A primitive of `weight α x * slope a x`. -/
def prim (a α : ℝ) (x : ℝ) : ℝ :=
  (-(ex a * ((x : ℂ) ^ (ex a - α) *
    (Complex.log x / (ex a - α) - 1 / (ex a - α) ^ 2)))).re

lemma hasDerivAt_model {a x : ℝ} (hx : 0 < x) : HasDerivAt (model a) (slope a x) x := by
  have hs : (x:ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx
  exact ((Complex.hasStrictDerivAt_cpow_const (c := ex a) hs).hasDerivAt.neg).real_of_complex

lemma hasDerivAt_prim {a α x : ℝ} (hx : 0 < x) :
    HasDerivAt (prim a α) (weight α x * slope a x) x := by
  set κ : ℂ := ex a - α with hκ
  have hκ0 : κ ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [hκ, ex] at this
  have hs : (x:ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx
  have hxne : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpow := (Complex.hasStrictDerivAt_cpow_const (c := κ) hs).hasDerivAt
  have hlog := (Complex.hasStrictDerivAt_log hs).hasDerivAt
  have h1 := (((hpow.mul ((hlog.div_const κ).sub_const (1 / κ ^ 2))).const_mul
    (ex a)).neg).real_of_complex
  have hX : (x:ℂ) ^ κ = (x:ℂ) ^ (κ - 1) * x := by
    rw [Complex.cpow_sub κ 1 hxne, Complex.cpow_one]
    field_simp
  have hc1 : (x:ℂ) ^ (κ - 1) = (x:ℂ) ^ (ex a - 1) * ((x ^ (-α) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le, ← Complex.cpow_add _ _ hxne, hκ]
    congr 1
    push_cast
    ring
  have hL : Complex.log (x:ℂ) = ((Real.log x : ℝ) : ℂ) := (Complex.ofReal_log hx.le).symm
  have key : -(ex a * (κ * (x:ℂ) ^ (κ - 1) * (Complex.log x / κ - 1 / κ ^ 2)
      + (x:ℂ) ^ κ * ((x:ℂ)⁻¹ / κ)))
      = ((Real.log x * x ^ (-α) : ℝ) : ℂ) * (-(ex a * (x:ℂ) ^ (ex a - 1))) := by
    rw [hX, hc1, hL]
    push_cast
    field_simp
    ring
  refine h1.congr_deriv ?_
  rw [key, Complex.re_ofReal_mul]
  rfl

lemma re_cpow_ex {a x : ℝ} (hx : 0 < x) :
    ((x : ℂ) ^ ex a).re = x ^ a * Real.cos (Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le,
    Complex.exp_re]
  simp only [ex, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  rw [Real.rpow_def_of_pos hx]
  ring_nf

lemma acc_sub_model {a x : ℝ} (hx : 0 < x) :
    acc (fun _ => 0) x - model a x = x ^ a * Real.cos (Real.log x) := by
  simp only [acc, Finset.sum_const_zero, model, Complex.neg_re, zero_sub, neg_neg]
  exact re_cpow_ex hx

lemma boundedStep_model {a : ℝ} (ha1 : a ≤ 1) : BoundedStep (model a) := by
  refine ⟨‖ex a‖, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx y hxy hyx
  have hd : ∀ t ∈ Ici (1:ℝ), HasDerivWithinAt (model a) (slope a t) (Ici 1) t := by
    intro t ht
    have ht1 : (1:ℝ) ≤ t := ht
    exact (hasDerivAt_model (by linarith)).hasDerivWithinAt
  have hb : ∀ t ∈ Ici (1:ℝ), ‖slope a t‖ ≤ ‖ex a‖ := by
    intro t ht
    have ht1 : (1:ℝ) ≤ t := ht
    have ht0 : 0 < t := by linarith
    calc ‖slope a t‖ = |(-(ex a * (t:ℂ) ^ (ex a - 1))).re| := Real.norm_eq_abs _
      _ ≤ ‖-(ex a * (t:ℂ) ^ (ex a - 1))‖ := Complex.abs_re_le_norm _
      _ = ‖ex a‖ * t ^ (a - 1) := by
          rw [norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simp [ex]
      _ ≤ ‖ex a‖ * 1 := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
      _ = ‖ex a‖ := mul_one _
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Ici 1)
    (mem_Ici.2 hx) (mem_Ici.2 (le_trans hx hxy))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  calc |model a y - model a x| ≤ ‖ex a‖ * |y - x| := h
    _ ≤ ‖ex a‖ * 1 := by
        gcongr
        rw [abs_le]
        constructor <;> linarith
    _ = ‖ex a‖ := mul_one _

lemma regular_prim {a α : ℝ} (hα : 0 < α) (hαa : α < a) (ha1 : a < 1) :
    Regular (fun t => tilted α (fun _ => 0) (Real.exp t) - prim a α (Real.exp t)) := by
  set κ : ℂ := ex a - α with hκ
  have hκre : κ.re = a - α := by simp [hκ, ex]
  have hκim : κ.im = 1 := by simp [hκ, ex]
  have hκ0 : κ ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hκim] at this
    simp at this
  set P : ℂ := ex a / κ with hP
  set Q : ℂ := -(ex a / κ ^ 2) with hQ
  have hf : (fun t => tilted α (fun _ => 0) (Real.exp t) - prim a α (Real.exp t))
      = fun t : ℝ => ((P * t + Q) * cexp (κ * t)).re := by
    funext t
    have hl : Complex.log ((Real.exp t : ℝ) : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
    simp only [tilted, mul_zero, Finset.sum_const_zero, zero_sub, prim]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'), hl,
      ← hκ, mul_comm (t : ℂ) κ, Complex.neg_re, neg_neg, hP, hQ]
    congr 1
    field_simp
    ring
  rw [hf]
  refine ⟨⟨?_, ?_⟩, fun z => (P / (κ + z) ^ 2 - Q / (κ + z)
      + conj P / (conj κ + z) ^ 2 - conj Q / (conj κ + z)) / 2, ?_, ?_⟩
  · exact (Complex.continuous_re.comp (by fun_prop)).measurable
  · refine ⟨‖P‖ + ‖Q‖, fun t ht => ?_⟩
    have hre : (κ * (t:ℂ)).re = (a - α) * t := by simp [Complex.mul_re, hκre, hκim]
    have hpq : ‖P * t + Q‖ ≤ ‖P‖ * t + ‖Q‖ := by
      calc ‖P * t + Q‖ ≤ ‖P * t‖ + ‖Q‖ := norm_add_le _ _
        _ = ‖P‖ * t + ‖Q‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    have he : Real.exp ((a - α) * t) ≤ Real.exp t := by
      apply Real.exp_le_exp.2
      nlinarith
    have h1 := Real.add_one_le_exp t
    have hP0 := norm_nonneg P
    have hQ0 := norm_nonneg Q
    have hexp := Real.exp_pos t
    calc |((P * t + Q) * cexp (κ * t)).re| ≤ ‖(P * t + Q) * cexp (κ * t)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖P * t + Q‖ * Real.exp ((a - α) * t) := by rw [norm_mul, Complex.norm_exp, hre]
      _ ≤ (‖P‖ * t + ‖Q‖) * Real.exp t := by gcongr
      _ ≤ ((‖P‖ + ‖Q‖) * Real.exp t) * Real.exp t := by
          have hm := mul_le_mul_of_nonneg_left h1 (add_nonneg hP0 hQ0)
          have hQt := mul_nonneg hQ0 ht
          have hstep : ‖P‖ * t + ‖Q‖ ≤ (‖P‖ + ‖Q‖) * Real.exp t := by nlinarith
          exact mul_le_mul_of_nonneg_right hstep hexp.le
      _ = (‖P‖ + ‖Q‖) * (Real.exp t * Real.exp t) := by ring
      _ = (‖P‖ + ‖Q‖) * Real.exp (2 * t) := by rw [← Real.exp_add, two_mul]
  · intro x hx
    have hne1 : κ + (x:ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp [hκim] at this
    have hne2 : conj κ + (x:ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp [hκim] at this
    have hA1 : AnalyticAt ℂ (fun z : ℂ => κ + z) (x:ℂ) := analyticAt_const.add analyticAt_id
    have hA2 : AnalyticAt ℂ (fun z : ℂ => conj κ + z) (x:ℂ) :=
      analyticAt_const.add analyticAt_id
    exact ((((analyticAt_const.div (hA1.pow 2) (pow_ne_zero 2 hne1)).sub
      (analyticAt_const.div hA1 hne1)).add
      (analyticAt_const.div (hA2.pow 2) (pow_ne_zero 2 hne2))).sub
      (analyticAt_const.div hA2 hne2)).div analyticAt_const two_ne_zero
  · intro z hz
    have h1 : (κ + z).re < 0 := by simp only [Complex.add_re, hκre]; linarith
    have h2 : (conj κ + z).re < 0 := by
      simp only [Complex.add_re, Complex.conj_re, hκre]; linarith
    have hpt : ∀ u : ℝ, ((((P * u + Q) * cexp (κ * u)).re : ℝ) : ℂ) * cexp (z * u)
        = ((P * u + Q) * cexp ((κ + z) * u)
          + (conj P * u + conj Q) * cexp ((conj κ + z) * u)) / 2 := by
      intro u
      rw [Complex.re_eq_add_conj]
      simp only [map_mul, map_add, Complex.conj_ofReal, ← Complex.exp_conj]
      rw [show (κ + z) * (u:ℂ) = κ * u + z * u by ring,
        show (conj κ + z) * (u:ℂ) = conj κ * u + z * u by ring,
        Complex.exp_add, Complex.exp_add]
      ring
    have hint1 := integrableOn_affine_exp h1 P Q
    have hint2 := integrableOn_affine_exp h2 (conj P) (conj Q)
    symm
    calc moment (fun t : ℝ => ((P * t + Q) * cexp (κ * t)).re) z
        = ∫ u in Ioi (0:ℝ), ((P * u + Q) * cexp ((κ + z) * u)
          + (conj P * u + conj Q) * cexp ((conj κ + z) * u)) / 2 := by
          unfold moment
          exact setIntegral_congr_fun measurableSet_Ioi fun u _ => hpt u
      _ = ((∫ u in Ioi (0:ℝ), (P * u + Q) * cexp ((κ + z) * u))
          + ∫ u in Ioi (0:ℝ), (conj P * u + conj Q) * cexp ((conj κ + z) * u)) / 2 := by
          rw [integral_div, integral_add hint1 hint2]
      _ = _ := by
          rw [laplace_affine h1, laplace_affine h2]
          ring

/-! ### Windows where the error stays large -/

lemma window_bad {a ε : ℝ} (hεa : ε < a) (C : ℝ) :
    ∃ᶠ r : ℕ in atTop, ∀ n : ℕ, r ^ 4 ≤ n → n ≤ (r + 1) ^ 4 →
      C * (n : ℝ) ^ ε < acc (fun _ => 0) n - model a n := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ y ≥ T, 2 * C < y ^ (a - ε) := by
    have := (tendsto_rpow_atTop (by linarith : 0 < a - ε)).eventually_gt_atTop (2 * C)
    obtain ⟨T, hT⟩ := eventually_atTop.1 this
    exact ⟨T, hT⟩
  rw [frequently_atTop]
  intro N
  set M : ℝ := max (N : ℝ) (max T 1) with hM
  have hMN : (N : ℝ) ≤ M := le_max_left _ _
  have hMT : T ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM1 : (1 : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨k, hk⟩ := exists_nat_gt (M + 6)
  set X := Real.exp (Real.pi * k / 2) with hX
  have hXk : (k : ℝ) ≤ X := by
    have h := Real.add_one_le_exp (Real.pi * k / 2)
    have hpi := Real.pi_gt_three
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hX0 : 0 ≤ X := (Real.exp_pos _).le
  set r := ⌊X⌋₊ with hr
  have hrX : (r : ℝ) ≤ X := Nat.floor_le hX0
  have hXr : X < r + 1 := Nat.lt_floor_add_one X
  have hrM : M + 4 < r := by linarith
  refine ⟨r, ?_, ?_⟩
  · have : (N : ℝ) < r := by linarith
    exact_mod_cast this.le
  · intro n hn1 hn2
    have hr0 : (0 : ℝ) < r := by linarith
    have hr4 : (4 : ℝ) ≤ r := by linarith
    have hn1' : (r : ℝ) ^ 4 ≤ n := by exact_mod_cast hn1
    have hn2' : (n : ℝ) ≤ ((r : ℝ) + 1) ^ 4 := by exact_mod_cast hn2
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1'
    rw [acc_sub_model hnpos]
    have hlog1 : 4 * Real.log r ≤ Real.log n := by
      calc 4 * Real.log r = Real.log ((r : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log n := Real.log_le_log (by positivity) hn1'
    have hlog2 : Real.log n ≤ 4 * Real.log (r + 1) := by
      calc Real.log n ≤ Real.log (((r : ℝ) + 1) ^ 4) := Real.log_le_log hnpos hn2'
        _ = 4 * Real.log (r + 1) := by rw [Real.log_pow]; norm_num
    have hXlog : Real.log X = Real.pi * k / 2 := Real.log_exp _
    have hA : Real.log r ≤ Real.pi * k / 2 := by
      rw [← hXlog]; exact Real.log_le_log hr0 hrX
    have hB : Real.pi * k / 2 < Real.log (r + 1) := by
      rw [← hXlog]; exact Real.log_lt_log (Real.exp_pos _) hXr
    have hgap : Real.log (r + 1) - Real.log r ≤ 1 / r := by
      rw [← Real.log_div (by positivity) hr0.ne']
      calc Real.log (((r : ℝ) + 1) / r) ≤ ((r : ℝ) + 1) / r - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / r := by field_simp; ring
    have h4r : 4 * (1 / (r : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hr0]; exact hr4
    have hdev : |Real.log n - k * (2 * Real.pi)| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hcos : 1 / 2 ≤ Real.cos (Real.log n) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := Real.log n - k * (2 * Real.pi))
      rw [Real.cos_sub_nat_mul_two_pi] at h
      have hsq : (Real.log n - k * (2 * Real.pi)) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]; exact hdev
      linarith
    have hnT : T ≤ (n : ℝ) := by
      have : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ r := by linarith
        calc (r : ℝ) = r ^ 1 := (pow_one _).symm
          _ ≤ r ^ 4 := pow_le_pow_right₀ this (by norm_num)
      linarith
    have h2C := hT n hnT
    have hsplit : (n : ℝ) ^ a = (n : ℝ) ^ (a - ε) * (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hnpos]; ring_nf
    have hε0 : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hnpos ε
    have ha0 : 0 ≤ (n : ℝ) ^ a := (Real.rpow_pos_of_pos hnpos a).le
    calc C * (n : ℝ) ^ ε < (n : ℝ) ^ (a - ε) / 2 * (n : ℝ) ^ ε := by nlinarith
      _ = (n : ℝ) ^ a * (1 / 2) := by rw [hsplit]; ring
      _ ≤ (n : ℝ) ^ a * Real.cos (Real.log n) := by gcongr

/-! ### The no-go statement -/

/-- The hypotheses of `Good.recurrence` hold, yet the error exceeds `C n ^ ε` on every
point of infinitely many windows `[r ^ 4, (r + 1) ^ 4]`, for every `C`. -/
theorem no_local_recurrence {α ε : ℝ} (hα : 0 < α) (hαε : α < ε) (hε : ε < 1) :
    ∃ (c : ℕ → ℝ) (g : ℝ → ℝ), Good α c g ∧ BoundedStep g ∧ (∀ n, |c n| ≤ 0) ∧
      ∀ C : ℝ, ∃ᶠ r : ℕ in atTop, ∀ n : ℕ, r ^ 4 ≤ n → n ≤ (r + 1) ^ 4 →
        C * (n : ℝ) ^ ε < acc c n - g n := by
  set a : ℝ := (ε + 1) / 2 with ha
  have hεa : ε < a := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith
  have hαa : α < a := by linarith
  refine ⟨fun _ => 0, model a, ⟨prim a α, slope a, ?_, regular_prim hα hαa ha1⟩,
    boundedStep_model ha1.le, fun n => by simp, fun C => window_bad hεa C⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact ⟨hasDerivAt_model hx, hasDerivAt_prim hx⟩

/-- No windowed version of `Good.recurrence`: its hypotheses do not give, eventually in
every window `[r ^ 4, (r + 1) ^ 4]`, a point with `acc c n - g n ≤ C n ^ ε`. -/
theorem not_windowed_recurrence {α ε : ℝ} (hα : 0 < α) (hαε : α < ε) (hε : ε < 1) :
    ¬ ∀ (c : ℕ → ℝ) (g : ℝ → ℝ) (B : ℝ), Good α c g → BoundedStep g → (∀ n, |c n| ≤ B) →
      ∃ C : ℝ, ∀ᶠ r : ℕ in atTop, ∃ n : ℕ, r ^ 4 ≤ n ∧ n ≤ (r + 1) ^ 4 ∧
        acc c n - g n ≤ C * (n : ℝ) ^ ε := by
  intro h
  obtain ⟨c, g, hg, hs, hc, hbad⟩ := no_local_recurrence hα hαε hε
  obtain ⟨C, hC⟩ := h c g 0 hg hs hc
  obtain ⟨r, ⟨n, h1, h2, h3⟩, h4⟩ := (hC.and_frequently (hbad C)).exists
  exact absurd h3 (not_le.2 (h4 n h1 h2))

end AegisOmega.Bias.Local

#print axioms AegisOmega.Bias.Local.no_local_recurrence
#print axioms AegisOmega.Bias.Local.not_windowed_recurrence

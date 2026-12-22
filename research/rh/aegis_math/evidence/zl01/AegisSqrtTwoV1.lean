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

import AegisRotateV1

/-!
# ZL-21: all characters mod 32, through `√2`

`LFunction_ne_zero_of_rot_riesz` extends ZL-20 by a rotation `w` with `‖w‖ ≤ 1`, `Re w > 0`:
the order-one Riesz check is run on `Re (w χ)`. Characters mod 32 are `χ(31) = ζ^{4ea}`,
`χ(5) = ζ^j` with `ζ = e^{2πi/8} = (√2/2)(1 + i)`, so `Re (ζ^t χ(n)) = p + (√2/2) q` with integer
tables `p, q`. Cesàro sums are `TC(n mod 32) + c⌊n/32⌋` in `ℤ + (√2/2)ℤ`; their nonnegativity is
checked by kernel `decide` against the rational bounds `0.7071 ≤ √2/2 ≤ 0.7072`.

`LFunction_mod32_ne_zero`: every Dirichlet character `χ ≠ 1` mod 32 has `L(x, χ) ≠ 0` for all real
`x > 0`. The pair `χ(31) = -1`, `χ(5) = ζ^{±3}` needs the rotation `t = ∓1`; all others use `t = 0`.

Real points only; RH is not proved.
-/

namespace AegisOmega.SqrtTwo
open Complex Set Filter Topology DirichletCharacter Real
open AegisOmega.Rotate
noncomputable section

/-! ### Rotation -/

lemma LSeries_rot_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (w : ℂ) {σ : ℝ}
    (hσ : 1 < σ) : LSeries (fun n => ((w * χ n).re : ℂ)) σ =
      (w * LSeries (fun n => χ n) σ + (starRingEnd ℂ) (w * LSeries (fun n => χ n) σ)) / 2 := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsum : Summable fun n => w * LSeries.term (fun n => χ n) σ n :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).mul_left w
  unfold LSeries
  rw [← tsum_mul_left, conj_tsum, ← hsum.tsum_add (Complex.summable_conj.2 hsum),
    ← tsum_div_const]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow (Nat.cast_nonneg _), mul_div_assoc', map_div₀, Complex.conj_ofReal,
    Complex.re_eq_add_conj]
  ring

/-- **Rotated Riesz criterion.** -/
theorem LFunction_ne_zero_of_rot_riesz {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (w : ℂ) (hw : ‖w‖ ≤ 1) (hw1 : 0 < w.re) {B : ℝ}
    (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, AF (fun k => (w * χ k).re) m ∧
      ∑ m ∈ Finset.range n, AF (fun k => (w * χ k).re) m ≤ B * (n + 1))
    {x : ℝ} (hx : 0 < x) : LFunction χ x ≠ 0 := by
  set R : ℂ → ℂ := fun s =>
    (w * LFunction χ s + (starRingEnd ℂ) (w * LFunction χ ((starRingEnd ℂ) s))) / 2
  have hd : Differentiable ℂ R := by
    intro z
    have h1 := (differentiable_LFunction hχ z).const_mul w
    have h2 : DifferentiableAt ℂ
        (starRingEnd ℂ ∘ (fun s => w * LFunction χ s) ∘ starRingEnd ℂ) z :=
      differentiableAt_conj_conj_iff.mpr ((differentiable_LFunction hχ _).const_mul w)
    exact (h1.add h2).div_const 2
  have hR : AnalyticOnNhd ℂ R {s : ℂ | 0 < s.re} :=
    hd.differentiableOn.analyticOnNhd (isOpen_lt continuous_const continuous_re)
  have hf : ∀ k : ℕ, |(w * χ k).re| ≤ 1 := fun k =>
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_one₀ hw (norm_nonneg _) (DirichletCharacter.norm_le_one χ _))
  have hf1 : 0 < (fun k : ℕ => (w * χ k).re) 1 := by simpa using hw1
  have hRσ : ∀ σ : ℝ, 1 < σ → R σ = LSeries (fun n => (((w * χ n).re : ℝ) : ℂ)) σ := by
    intro σ hσ
    rw [LSeries_rot_eq χ w hσ, ← LFunction_eq_LSeries χ (by simpa using hσ)]
    simp only [R, Complex.conj_ofReal]
  obtain ⟨r, hr, hRx⟩ := re_pos_of_riesz hf hf1 hC hR hRσ hx
  intro h0
  have : R x = 0 := by
    simp only [R, Complex.conj_ofReal, h0, mul_zero, map_zero, add_zero, zero_div]
  rw [this] at hRx
  exact hr.ne' (by exact_mod_cast hRx.symm)

/-! ### `√2 / 2` and the eighth root of unity -/

/-- `√2 / 2`. -/
def s : ℝ := Real.sqrt 2 / 2

lemma s_sq : s ^ 2 = 1 / 2 := by
  unfold s; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma s_nonneg : 0 ≤ s := by unfold s; positivity

lemma s_lo : (7071 : ℝ) / 10000 ≤ s := by nlinarith [s_sq, s_nonneg]

lemma s_hi : s ≤ (7072 : ℝ) / 10000 := by nlinarith [s_sq, s_nonneg]

/-- `ζ = e^{2πi/8}`. -/
def ζ : ℂ := cexp (2 * π * I / (8 : ℕ))

lemma ζ_prim : IsPrimitiveRoot ζ 8 := Complex.isPrimitiveRoot_exp 8 (by norm_num)

lemma ζ_norm : ‖ζ‖ = 1 := ζ_prim.norm'_eq_one (by norm_num)

lemma ζ_eq : ζ = (s : ℂ) + s * I := by
  have h : 2 * π * I / ((8 : ℕ) : ℂ) = ((π / 4 : ℝ) : ℂ) * I := by push_cast; ring
  rw [ζ, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  rfl

lemma ζ_sq : ζ ^ 2 = I := by
  have h : (s : ℂ) ^ 2 = 1 / 2 := by rw [← Complex.ofReal_pow, s_sq]; norm_num
  rw [ζ_eq]
  linear_combination (2 * I) * h + (s : ℂ) ^ 2 * Complex.I_sq

lemma ζ_pow4 : ζ ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, ζ_sq, I_sq]

/-- Integer part of `Re ζ^m`. -/
def P (m : ℕ) : ℤ := [1, 0, 0, 0, -1, 0, 0, 0].getD m 0

/-- `√2/2` part of `Re ζ^m`. -/
def Q (m : ℕ) : ℤ := [0, 1, 0, -1, 0, -1, 0, 1].getD m 0

lemma re_ζ_pow (m : ℕ) : (ζ ^ m).re = P (m % 8) + s * Q (m % 8) := by
  have hm : ζ ^ m = ζ ^ (m % 8) := by
    conv_lhs => rw [← Nat.div_add_mod m 8, pow_add, pow_mul, ζ_prim.pow_eq_one, one_pow, one_mul]
  have hre : ζ.re = s := by rw [ζ_eq]; simp
  have him : ζ.im = s := by rw [ζ_eq]; simp
  rw [hm]
  have hr : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize m % 8 = r at hr ⊢
  interval_cases r
  · simp [P, Q]
  · simp [P, Q, hre]
  · simp [P, Q, ζ_sq]
  · rw [pow_succ, ζ_sq]; simp [P, Q, Complex.mul_re, hre, him]
  · simp [P, Q, ζ_pow4]
  · rw [pow_succ, ζ_pow4]; simp [P, Q, hre]
  · rw [show 6 = 4 + 2 from rfl, pow_add, ζ_pow4, ζ_sq]; simp [P, Q]
  · rw [pow_succ, show 6 = 4 + 2 from rfl, pow_add, ζ_pow4, ζ_sq]
    simp [P, Q, Complex.mul_re, hre, him]

/-! ### Characters mod 32 -/

/-- Exponent of `31` in the residue `r`. -/
def aIdx (r : ℕ) : ℕ := [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1].getD r 0

/-- Exponent of `5` in the residue `r`. -/
def bIdx (r : ℕ) : ℕ := [0, 0, 0, 3, 0, 1, 0, 2, 0, 6, 0, 5, 0, 7, 0, 4, 0, 4, 0, 7, 0, 5, 0, 6, 0, 2, 0, 1, 0, 3, 0, 0].getD r 0

lemma hres : ∀ r < 32, r % 2 = 1 → ((r : ℕ) : ZMod 32) = 31 ^ aIdx r * 5 ^ bIdx r := by
  decide +kernel

lemma heven : ∀ r < 32, r % 2 = 0 → ((r : ℕ) : ZMod 32) * 16 = 0 := by decide +kernel

lemma nonunit_of_mul {a b : ZMod 32} (h : a * b = 0) (hb : b ≠ 0) : ¬ IsUnit a :=
  fun hu => hb (hu.mul_right_eq_zero.1 h)

lemma hval (χ : DirichletCharacter ℂ 32) {ea j : ℕ} (he : χ 31 = ζ ^ (4 * ea))
    (hu : χ 5 = ζ ^ j) (k : ℕ) : χ k =
      if k % 32 % 2 = 1 then ζ ^ (4 * ea * aIdx (k % 32) + j * bIdx (k % 32)) else 0 := by
  have hk : ((k : ℕ) : ZMod 32) = ((k % 32 : ℕ) : ZMod 32) := (ZMod.natCast_mod k 32).symm
  rw [hk]
  have hr : k % 32 < 32 := Nat.mod_lt _ (by norm_num)
  generalize k % 32 = r at hr ⊢
  split_ifs with h
  · rw [hres r hr h, map_mul, map_pow, map_pow, he, hu, ← pow_mul, ← pow_mul, ← pow_add]
  · exact χ.map_nonunit (nonunit_of_mul (b := 16) (heven r hr (by omega)) (by decide))

/-- Integer part of `Re (ζ^t χ(r))`. -/
def Pf (ea j t r : ℕ) : ℤ :=
  if r % 2 = 1 then P ((t + (4 * ea * aIdx r + j * bIdx r)) % 8) else 0

/-- `√2/2` part of `Re (ζ^t χ(r))`. -/
def Qf (ea j t r : ℕ) : ℤ :=
  if r % 2 = 1 then Q ((t + (4 * ea * aIdx r + j * bIdx r)) % 8) else 0

lemma hf (χ : DirichletCharacter ℂ 32) {ea j : ℕ} (he : χ 31 = ζ ^ (4 * ea))
    (hu : χ 5 = ζ ^ j) (t k : ℕ) :
    (ζ ^ t * χ k).re = Pf ea j t (k % 32) + s * Qf ea j t (k % 32) := by
  rw [hval χ he hu k]
  unfold Pf Qf
  split_ifs
  · rw [← pow_add, re_ζ_pow]
  · simp

lemma nonneg_of_int {p q : ℤ} (h1 : 0 ≤ 10000 * p + 7071 * q) (h2 : 0 ≤ 10000 * p + 7072 * q) :
    0 ≤ (p : ℝ) + s * q := by
  have h1' : (0 : ℝ) ≤ 10000 * p + 7071 * q := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ 10000 * p + 7072 * q := by exact_mod_cast h2
  rcases le_or_gt 0 q with hq | hq
  · have : (7071 : ℝ) / 10000 * q ≤ s * q :=
      mul_le_mul_of_nonneg_right s_lo (by exact_mod_cast hq)
    linarith
  · have : (7072 : ℝ) / 10000 * q ≤ s * q :=
      mul_le_mul_of_nonpos_right s_hi (by exact_mod_cast hq.le)
    linarith

lemma bound_le (p q : ℤ) : (p : ℝ) + s * q ≤ |(p : ℝ)| + |(q : ℝ)| := by
  have h1 := mul_nonneg s_nonneg (sub_nonneg.2 (le_abs_self (q : ℝ)))
  have h2 := mul_nonneg (by linarith [s_hi] : (0 : ℝ) ≤ 1 - s) (abs_nonneg (q : ℝ))
  nlinarith [le_abs_self (p : ℝ)]

lemma AF_of_table2 {f : ℕ → ℝ} (Tp Tq TAp TAq : ℕ → ℤ)
    (hf : ∀ k, f k = Tp (k % 32) + s * Tq (k % 32)) (hA0 : TAp 0 = 0 ∧ TAq 0 = 0)
    (hstep : ∀ r < 32, TAp ((r + 1) % 32) = TAp r + Tp ((r + 1) % 32) ∧
      TAq ((r + 1) % 32) = TAq r + Tq ((r + 1) % 32)) (k : ℕ) :
    AF f k = TAp (k % 32) + s * TAq (k % 32) := by
  induction k with
  | zero => simp [AF, hA0.1, hA0.2]
  | succ k ih =>
    have hs : AF f (k + 1) = AF f k + f (k + 1) := by
      simp only [AF]; rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hs, ih, hf, show (k + 1) % 32 = (k % 32 + 1) % 32 by omega]
    obtain ⟨h1, h2⟩ := hstep (k % 32) (Nat.mod_lt _ (by norm_num))
    rw [h1, h2]; push_cast; ring

lemma sum_table (T TC : ℕ → ℤ) (c : ℤ) (h0 : TC 0 = 0)
    (hs : ∀ r < 32, TC ((r + 1) % 32) + c * (if r = 31 then 1 else 0) = TC r + T r) (n : ℕ) :
    ∑ m ∈ Finset.range n, T (m % 32) = TC (n % 32) + c * (n / 32 : ℕ) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := hs (n % 32) (Nat.mod_lt _ (by norm_num))
    rw [show (n + 1) % 32 = (n % 32 + 1) % 32 by omega]
    by_cases h31 : n % 32 = 31
    · rw [if_pos h31] at h
      rw [show (n + 1) / 32 = n / 32 + 1 by omega]; push_cast; linarith
    · rw [if_neg h31] at h
      rw [show (n + 1) / 32 = n / 32 by omega]; linarith

lemma cesaro_of_table2 {f : ℕ → ℝ} (TAp TAq TCp TCq : ℕ → ℤ) (cp cq M : ℤ)
    (hA : ∀ k, AF f k = TAp (k % 32) + s * TAq (k % 32)) (hC0 : TCp 0 = 0 ∧ TCq 0 = 0)
    (hstep : ∀ r < 32, TCp ((r + 1) % 32) + cp * (if r = 31 then 1 else 0) = TCp r + TAp r ∧
      TCq ((r + 1) % 32) + cq * (if r = 31 then 1 else 0) = TCq r + TAq r)
    (hTC : ∀ r < 32, (0 ≤ 10000 * TCp r + 7071 * TCq r ∧ 0 ≤ 10000 * TCp r + 7072 * TCq r) ∧
      |TCp r| + |TCq r| ≤ M)
    (hc : 0 ≤ 10000 * cp + 7071 * cq ∧ 0 ≤ 10000 * cp + 7072 * cq) (n : ℕ) :
    0 ≤ ∑ m ∈ Finset.range n, AF f m ∧
      ∑ m ∈ Finset.range n, AF f m ≤ ((M + |cp| + |cq| : ℤ) : ℝ) * (n + 1) := by
  have hp := sum_table TAp TCp cp hC0.1 (fun r hr => (hstep r hr).1) n
  have hq := sum_table TAq TCq cq hC0.2 (fun r hr => (hstep r hr).2) n
  have hre : ∑ m ∈ Finset.range n, AF f m = ((TCp (n % 32) + cp * (n / 32 : ℕ) : ℤ) : ℝ) +
      s * ((TCq (n % 32) + cq * (n / 32 : ℕ) : ℤ) : ℝ) := by
    rw [← hp, ← hq]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hA m
  rw [hre]
  obtain ⟨⟨h1, h2⟩, hM⟩ := hTC (n % 32) (Nat.mod_lt _ (by norm_num))
  have hT := nonneg_of_int h1 h2
  have hcc := nonneg_of_int hc.1 hc.2
  have hM' : |(TCp (n % 32) : ℝ)| + |(TCq (n % 32) : ℝ)| ≤ M := by exact_mod_cast hM
  have hb1 := bound_le (TCp (n % 32)) (TCq (n % 32))
  have hb2 := bound_le cp cq
  have hq0 : (0 : ℝ) ≤ ((n / 32 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hqn : ((n / 32 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 32
  have hK : (0 : ℝ) ≤ |(cp : ℝ)| + |(cq : ℝ)| := by positivity
  have hM0 : (0 : ℝ) ≤ M := le_trans (by positivity) hM'
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 := mul_nonneg hq0 hcc
  have e2 := mul_le_mul_of_nonneg_left hb2 hq0
  have e3 := mul_le_mul_of_nonneg_right hqn hK
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_abs]
  constructor
  · nlinarith
  · nlinarith

lemma ζ_pow_re_pos {t : ℕ} (ht : t = 0 ∨ t = 1 ∨ t = 7) : 0 < (ζ ^ t).re := by
  rw [re_ζ_pow]
  rcases ht with rfl | rfl | rfl <;> simp [P, Q] <;> linarith [s_lo]

theorem close32 (χ : DirichletCharacter ℂ 32) (hχ : χ ≠ 1) {ea j t : ℕ}
    (he : χ 31 = ζ ^ (4 * ea)) (hu : χ 5 = ζ ^ j) (ht : t = 0 ∨ t = 1 ∨ t = 7)
    (TAp TAq TCp TCq : ℕ → ℤ) (cp cq M : ℤ) (hA0 : TAp 0 = 0 ∧ TAq 0 = 0)
    (hAs : ∀ r < 32, TAp ((r + 1) % 32) = TAp r + Pf ea j t ((r + 1) % 32) ∧
      TAq ((r + 1) % 32) = TAq r + Qf ea j t ((r + 1) % 32))
    (hC0 : TCp 0 = 0 ∧ TCq 0 = 0)
    (hCs : ∀ r < 32, TCp ((r + 1) % 32) + cp * (if r = 31 then 1 else 0) = TCp r + TAp r ∧
      TCq ((r + 1) % 32) + cq * (if r = 31 then 1 else 0) = TCq r + TAq r)
    (hTC : ∀ r < 32, (0 ≤ 10000 * TCp r + 7071 * TCq r ∧ 0 ≤ 10000 * TCp r + 7072 * TCq r) ∧
      |TCp r| + |TCq r| ≤ M)
    (hc : 0 ≤ 10000 * cp + 7071 * cq ∧ 0 ≤ 10000 * cp + 7072 * cq) {x : ℝ} (hx : 0 < x) :
    LFunction χ x ≠ 0 :=
  LFunction_ne_zero_of_rot_riesz χ hχ (ζ ^ t) (by rw [norm_pow, ζ_norm, one_pow])
    (ζ_pow_re_pos ht)
    (cesaro_of_table2 (f := fun k => (ζ ^ t * χ k).re) TAp TAq TCp TCq cp cq M
      (AF_of_table2 (Pf ea j t) (Qf ea j t) TAp TAq (fun k => hf χ he hu t k) hA0 hAs)
      hC0 hCs hTC hc) hx

lemma e_cases32 (χ : DirichletCharacter ℂ 32) : ∃ ea < 2, χ 31 = ζ ^ (4 * ea) := by
  have h2 : χ 31 ^ 2 = 1 := by
    rw [← map_pow, show (31 : ZMod 32) ^ 2 = 1 by decide, map_one]
  have h : (χ 31 - 1) * (χ 31 + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨0, by norm_num, by simp [sub_eq_zero.1 h]⟩
  · exact ⟨1, by norm_num, by rw [mul_one, ζ_pow4]; exact eq_neg_of_add_eq_zero_left h⟩

lemma u_cases32 (χ : DirichletCharacter ℂ 32) : ∃ j < 8, χ 5 = ζ ^ j := by
  have h8 : χ 5 ^ 8 = 1 := by
    rw [← map_pow, show (5 : ZMod 32) ^ 8 = 1 by decide, map_one]
  obtain ⟨i, hi, hζ⟩ := ζ_prim.eq_pow_of_pow_eq_one h8
  exact ⟨i, hi, hζ.symm⟩

lemma one_of32 (χ : DirichletCharacter ℂ 32) (he : χ 31 = ζ ^ (4 * 0)) (hu : χ 5 = ζ ^ 0) :
    χ = 1 := by
  refine MulChar.ext fun a => ?_
  rw [MulChar.one_apply_coe]
  have hv : ((a : ZMod 32).val : ZMod 32) = (a : ZMod 32) := ZMod.natCast_zmod_val _
  have hcop : Nat.Coprime (a : ZMod 32).val 32 := by
    rw [← ZMod.isUnit_iff_coprime, hv]; exact a.isUnit
  have hodd : (a : ZMod 32).val % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ (a : ZMod 32).val := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 : 2 ∣ Nat.gcd (a : ZMod 32).val 32 := Nat.dvd_gcd hd (by norm_num)
    rw [hcop.gcd_eq_one] at h2
    norm_num at h2
  rw [← hv, hval χ he hu, Nat.mod_eq_of_lt (ZMod.val_lt (a : ZMod 32)), if_pos hodd]
  simp

/-! ### Tables -/

/-- Table `ap`, case `0,1`. -/
def ap01 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0].getD r 0

/-- Table `aq`, case `0,1`. -/
def aq01 (r : ℕ) : ℤ := [0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0].getD r 0

/-- Table `cp`, case `0,1`. -/
def cp01 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0].getD r 0

/-- Table `cq`, case `0,1`. -/
def cq01 (r : ℕ) : ℤ := [0, 0, 0, 0, -1, -2, -2, -2, -2, -2, -2, -2, -3, -4, -4, -4, -4, -4, -4, -4, -3, -2, -2, -2, -2, -2, -2, -2, -1, 0, 0, 0].getD r 0

/-- Table `ap`, case `0,2`. -/
def ap02 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0].getD r 0

/-- Table `aq`, case `0,2`. -/
def aq02 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `cp`, case `0,2`. -/
def cp02 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 6, 6, 5, 4, 3, 2, 1, 0, 0, 0, 1, 2, 3, 4, 5, 6, 6, 6, 5, 4, 3, 2, 1, 0].getD r 0

/-- Table `cq`, case `0,2`. -/
def cq02 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `ap`, case `0,3`. -/
def ap03 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0].getD r 0

/-- Table `aq`, case `0,3`. -/
def aq03 (r : ℕ) : ℤ := [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0].getD r 0

/-- Table `cp`, case `0,3`. -/
def cp03 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0].getD r 0

/-- Table `cq`, case `0,3`. -/
def cq03 (r : ℕ) : ℤ := [0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0].getD r 0

/-- Table `ap`, case `0,4`. -/
def ap04 (r : ℕ) : ℤ := [0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0].getD r 0

/-- Table `aq`, case `0,4`. -/
def aq04 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `cp`, case `0,4`. -/
def cp04 (r : ℕ) : ℤ := [0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 1, 2, 2, 2, 1, 0].getD r 0

/-- Table `cq`, case `0,4`. -/
def cq04 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `ap`, case `0,5`. -/
def ap05 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0].getD r 0

/-- Table `aq`, case `0,5`. -/
def aq05 (r : ℕ) : ℤ := [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0].getD r 0

/-- Table `cp`, case `0,5`. -/
def cp05 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0].getD r 0

/-- Table `cq`, case `0,5`. -/
def cq05 (r : ℕ) : ℤ := [0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 0, 0, 0].getD r 0

/-- Table `ap`, case `0,6`. -/
def ap06 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0].getD r 0

/-- Table `aq`, case `0,6`. -/
def aq06 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `cp`, case `0,6`. -/
def cp06 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 6, 6, 5, 4, 3, 2, 1, 0, 0, 0, 1, 2, 3, 4, 5, 6, 6, 6, 5, 4, 3, 2, 1, 0].getD r 0

/-- Table `cq`, case `0,6`. -/
def cq06 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `ap`, case `0,7`. -/
def ap07 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0].getD r 0

/-- Table `aq`, case `0,7`. -/
def aq07 (r : ℕ) : ℤ := [0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0].getD r 0

/-- Table `cp`, case `0,7`. -/
def cp07 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0].getD r 0

/-- Table `cq`, case `0,7`. -/
def cq07 (r : ℕ) : ℤ := [0, 0, 0, 0, -1, -2, -2, -2, -2, -2, -2, -2, -3, -4, -4, -4, -4, -4, -4, -4, -3, -2, -2, -2, -2, -2, -2, -2, -1, 0, 0, 0].getD r 0

/-- Table `ap`, case `1,0`. -/
def ap10 (r : ℕ) : ℤ := [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0].getD r 0

/-- Table `aq`, case `1,0`. -/
def aq10 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `cp`, case `1,0`. -/
def cp10 (r : ℕ) : ℤ := [0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7, 8, 8, 8, 9, 10, 10, 10, 11, 12, 12, 12, 13, 14, 14, 14, 15, 16].getD r 0

/-- Table `cq`, case `1,0`. -/
def cq10 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `ap`, case `1,1`. -/
def ap11 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0].getD r 0

/-- Table `aq`, case `1,1`. -/
def aq11 (r : ℕ) : ℤ := [0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0].getD r 0

/-- Table `cp`, case `1,1`. -/
def cp11 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32].getD r 0

/-- Table `cq`, case `1,1`. -/
def cq11 (r : ℕ) : ℤ := [0, 0, 0, 0, 1, 2, 4, 6, 8, 10, 12, 14, 17, 20, 24, 28, 32, 36, 40, 44, 47, 50, 52, 54, 56, 58, 60, 62, 63, 64, 64, 64].getD r 0

/-- Table `ap`, case `1,2`. -/
def ap12 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0].getD r 0

/-- Table `aq`, case `1,2`. -/
def aq12 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `cp`, case `1,2`. -/
def cp12 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 16, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32].getD r 0

/-- Table `cq`, case `1,2`. -/
def cq12 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `ap`, case `1,3`. -/
def ap13 (r : ℕ) : ℤ := [0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0].getD r 0

/-- Table `aq`, case `1,3`. -/
def aq13 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 0].getD r 0

/-- Table `cp`, case `1,3`. -/
def cp13 (r : ℕ) : ℤ := [0, 0, 0, 0, -1, -2, -3, -4, -5, -6, -7, -8, -9, -10, -12, -14, -16, -18, -20, -22, -23, -24, -25, -26, -27, -28, -29, -30, -31, -32, -32, -32].getD r 0

/-- Table `cq`, case `1,3`. -/
def cq13 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 8, 10, 13, 16, 19, 22, 25, 28, 32, 36, 39, 42, 45, 48, 51, 54, 56, 58, 59, 60, 61, 62, 63, 64].getD r 0

/-- Table `ap`, case `1,4`. -/
def ap14 (r : ℕ) : ℤ := [0, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 1, 1, 0].getD r 0

/-- Table `aq`, case `1,4`. -/
def aq14 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `cp`, case `1,4`. -/
def cp14 (r : ℕ) : ℤ := [0, 0, 1, 2, 4, 6, 7, 8, 8, 8, 9, 10, 12, 14, 15, 16, 16, 16, 17, 18, 20, 22, 23, 24, 24, 24, 25, 26, 28, 30, 31, 32].getD r 0

/-- Table `cq`, case `1,4`. -/
def cq14 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `ap`, case `1,5`. -/
def ap15 (r : ℕ) : ℤ := [0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -2, -2, -2, -2, -2, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 0, 0].getD r 0

/-- Table `aq`, case `1,5`. -/
def aq15 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 0].getD r 0

/-- Table `cp`, case `1,5`. -/
def cp15 (r : ℕ) : ℤ := [0, 0, 0, 0, -1, -2, -3, -4, -5, -6, -7, -8, -9, -10, -12, -14, -16, -18, -20, -22, -23, -24, -25, -26, -27, -28, -29, -30, -31, -32, -32, -32].getD r 0

/-- Table `cq`, case `1,5`. -/
def cq15 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 8, 10, 13, 16, 19, 22, 25, 28, 32, 36, 39, 42, 45, 48, 51, 54, 56, 58, 59, 60, 61, 62, 63, 64].getD r 0

/-- Table `ap`, case `1,6`. -/
def ap16 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0].getD r 0

/-- Table `aq`, case `1,6`. -/
def aq16 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `cp`, case `1,6`. -/
def cp16 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 16, 16, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32].getD r 0

/-- Table `cq`, case `1,6`. -/
def cq16 (r : ℕ) : ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD r 0

/-- Table `ap`, case `1,7`. -/
def ap17 (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0].getD r 0

/-- Table `aq`, case `1,7`. -/
def aq17 (r : ℕ) : ℤ := [0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0].getD r 0

/-- Table `cp`, case `1,7`. -/
def cp17 (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32].getD r 0

/-- Table `cq`, case `1,7`. -/
def cq17 (r : ℕ) : ℤ := [0, 0, 0, 0, 1, 2, 4, 6, 8, 10, 12, 14, 17, 20, 24, 28, 32, 36, 40, 44, 47, 50, 52, 54, 56, 58, 60, 62, 63, 64, 64, 64].getD r 0

/-- **ZL-21.** Every nontrivial Dirichlet character mod 32 has no real zero `x > 0`. -/
theorem LFunction_mod32_ne_zero (χ : DirichletCharacter ℂ 32) (hχ : χ ≠ 1) {x : ℝ}
    (hx : 0 < x) : LFunction χ x ≠ 0 := by
  obtain ⟨ea, hea, he⟩ := e_cases32 χ
  obtain ⟨j, hj, hu⟩ := u_cases32 χ
  interval_cases ea <;> interval_cases j
  · exact absurd (one_of32 χ he hu) hχ
  · exact close32 χ hχ (ea := 0) (j := 1) (t := 0) he hu (by norm_num) ap01 aq01 cp01 cq01
      (0) (0) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 0) (j := 2) (t := 0) he hu (by norm_num) ap02 aq02 cp02 cq02
      (0) (0) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 0) (j := 3) (t := 0) he hu (by norm_num) ap03 aq03 cp03 cq03
      (0) (0) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 0) (j := 4) (t := 0) he hu (by norm_num) ap04 aq04 cp04 cq04
      (0) (0) 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 0) (j := 5) (t := 0) he hu (by norm_num) ap05 aq05 cp05 cq05
      (0) (0) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 0) (j := 6) (t := 0) he hu (by norm_num) ap06 aq06 cp06 cq06
      (0) (0) 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 0) (j := 7) (t := 0) he hu (by norm_num) ap07 aq07 cp07 cq07
      (0) (0) 18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 1) (j := 0) (t := 0) he hu (by norm_num) ap10 aq10 cp10 cq10
      (16) (0) 16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 1) (j := 1) (t := 0) he hu (by norm_num) ap11 aq11 cp11 cq11
      (32) (64) 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 1) (j := 2) (t := 0) he hu (by norm_num) ap12 aq12 cp12 cq12
      (32) (0) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 1) (j := 3) (t := 7) he hu (by norm_num) ap13 aq13 cp13 cq13
      (-32) (64) 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 1) (j := 4) (t := 0) he hu (by norm_num) ap14 aq14 cp14 cq14
      (32) (0) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 1) (j := 5) (t := 1) he hu (by norm_num) ap15 aq15 cp15 cq15
      (-32) (64) 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 1) (j := 6) (t := 0) he hu (by norm_num) ap16 aq16 cp16 cq16
      (32) (0) 32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  · exact close32 χ hχ (ea := 1) (j := 7) (t := 0) he hu (by norm_num) ap17 aq17 cp17 cq17
      (32) (64) 96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hx

end

end AegisOmega.SqrtTwo

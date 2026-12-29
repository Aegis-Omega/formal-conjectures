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

import AegisOrderTwoV1

/-!
# ZL-24: certificate checker for characters mod `2^a`

One generic theorem, `LFunction_ne_zero_of_cert`, replaces the hand-written tables of ZL-20..23.
For a modulus `q` with `(ℤ/q)^× = ⟨-1⟩ × ⟨5⟩` and `5` of order `m` (`4 ∣ m`), character values are
`ζ_m^k`, and `Re ζ_m^k = cos(2πk/m)` is an integer vector in the basis
`β_i = cos(2πi/m)`, `i < m/4` (`cos_tab`). Bounds for `β_i` start from the Taylor bound
`Real.cos_bound` at `2πi/(m·2^r)` and use `cos 2y = 2cos²y - 1` with outward rounding to `ℤ/D`
(`start_sound`, `chk_sound`, `bnd_sound`). Partial sums, first and second moments over one period
are computed inside Lean (`accum`, `TA`, `TC`, `TD`); their recurrences (`Rel`) and the order-two
Bernstein conditions (`Pos`) are checked by kernel `decide` in the per-modulus file that
`gen_cert.py` writes. A certificate is a rotation `t` and a bound `M` per character; the excluded
characters are listed explicitly in the statement.

Real points only; RH is not proved.
-/

namespace AegisOmega.Cert
open Complex Set Filter Topology DirichletCharacter Real
open AegisOmega.Rotate (AF)
open AegisOmega.OrderTwo (H2 S1 S2 S2_succ H2_formula LFunction_ne_zero_of_rot_riesz2)
noncomputable section

/-! ### Integer vectors -/

/-- Coefficient vectors. -/
abbrev V := List ℤ

/-- Pointwise sum. -/
def vadd : V → V → V
  | [], w => w
  | a :: v, [] => a :: v
  | a :: v, b :: w => (a + b) :: vadd v w

/-- Scalar multiple. -/
def vsmul (k : ℤ) : V → V
  | [] => []
  | a :: v => (k * a) :: vsmul k v

/-- Unit vector. -/
def unitV : ℕ → V
  | 0 => [1]
  | i + 1 => 0 :: unitV i

/-- Evaluation against `β`, starting at index `i`. -/
def evA (β : ℕ → ℝ) : V → ℕ → ℝ
  | [], _ => 0
  | a :: v, i => a * β i + evA β v (i + 1)

lemma evA_vadd (β : ℕ → ℝ) : ∀ (v w : V) (i : ℕ), evA β (vadd v w) i = evA β v i + evA β w i
  | [], w, i => by simp [vadd, evA]
  | a :: v, [], i => by simp [vadd, evA]
  | a :: v, b :: w, i => by
    simp only [vadd, evA, evA_vadd β v w (i + 1)]; push_cast; ring

lemma evA_vsmul (β : ℕ → ℝ) (k : ℤ) : ∀ (v : V) (i : ℕ), evA β (vsmul k v) i = k * evA β v i
  | [], i => by simp [vsmul, evA]
  | a :: v, i => by
    simp only [vsmul, evA, evA_vsmul β k v (i + 1)]; push_cast; ring

lemma evA_unit (β : ℕ → ℝ) : ∀ (k i : ℕ), evA β (unitV k) i = β (i + k)
  | 0, i => by simp [unitV, evA]
  | k + 1, i => by
    simp only [unitV, evA, evA_unit β k (i + 1)]
    rw [show i + 1 + k = i + (k + 1) by omega]; simp

lemma evA_nil (β : ℕ → ℝ) (i : ℕ) : evA β [] i = 0 := rfl

lemma evA_zeros (β : ℕ → ℝ) : ∀ (v : V) (i : ℕ), v.all (· == 0) = true → evA β v i = 0
  | [], _, _ => rfl
  | a :: v, i, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [evA, h.1, evA_zeros β v (i + 1) (by simpa using h.2)]; simp

/-- Lower end of the interval test. -/
def posA (Lb Ub : ℕ → ℤ) : V → ℕ → ℤ
  | [], _ => 0
  | a :: v, i => min (Lb i * a) (Ub i * a) + posA Lb Ub v (i + 1)

/-- `ℓ¹` norm. -/
def nrmA : V → ℤ
  | [] => 0
  | a :: v => |a| + nrmA v

lemma term_geD {x D : ℝ} (hD : 0 < D) {l u : ℤ} (hl : (l : ℝ) / D ≤ x) (hu : x ≤ (u : ℝ) / D)
    (a : ℤ) : (min (l * a) (u * a) : ℤ) / D ≤ a * x := by
  rw [div_le_iff₀ hD]
  rw [div_le_iff₀ hD] at hl
  rw [le_div_iff₀ hD] at hu
  push_cast
  rcases le_total 0 a with ha | ha
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    calc min ((l : ℝ) * a) (u * a) ≤ l * a := min_le_left _ _
      _ ≤ x * D * a := mul_le_mul_of_nonneg_right hl ha'
      _ = a * x * D := by ring
  · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    calc min ((l : ℝ) * a) (u * a) ≤ u * a := min_le_right _ _
      _ ≤ x * D * a := mul_le_mul_of_nonpos_right hu ha'
      _ = a * x * D := by ring

lemma posA_le (β : ℕ → ℝ) (Lb Ub : ℕ → ℤ) {D : ℝ} (hD : 0 < D)
    (hb : ∀ i, (Lb i : ℝ) / D ≤ β i ∧ β i ≤ Ub i / D) :
    ∀ (v : V) (i : ℕ), (posA Lb Ub v i : ℝ) / D ≤ evA β v i
  | [], i => by simp [posA, evA]
  | a :: v, i => by
    have h1 := term_geD hD (hb i).1 (hb i).2 a
    have h2 := posA_le β Lb Ub hD hb v (i + 1)
    simp only [posA, evA]
    push_cast at h1 ⊢
    rw [add_div]; linarith

lemma evA_le_nrm (β : ℕ → ℝ) (hβ : ∀ i, |β i| ≤ 1) : ∀ (v : V) (i : ℕ), evA β v i ≤ nrmA v
  | [], i => by simp [evA, nrmA]
  | a :: v, i => by
    have h1 := evA_le_nrm β hβ v (i + 1)
    have h2 : (a : ℝ) * β i ≤ |(a : ℝ)| := by
      calc (a : ℝ) * β i ≤ |(a : ℝ) * β i| := le_abs_self _
        _ = |(a : ℝ)| * |β i| := abs_mul _ _
        _ ≤ |(a : ℝ)| * 1 := mul_le_mul_of_nonneg_left (hβ i) (abs_nonneg _)
        _ = |(a : ℝ)| := mul_one _
    simp only [evA, nrmA]; push_cast; linarith

/-! ### The cosine basis -/

/-- `β_i = cos (2πi/m)`. -/
def β (m : ℕ) (i : ℕ) : ℝ := Real.cos (2 * π * i / m)

lemma β_abs (m i : ℕ) : |β m i| ≤ 1 := Real.abs_cos_le_one _

/-- `cos (2πk/m)` as a vector in the basis `β_i`, `i < m/4`. -/
def tabV (m k : ℕ) : V :=
  if k < m / 4 then unitV k
  else if k = m / 4 then []
  else if k < 2 * (m / 4) then vsmul (-1) (unitV (2 * (m / 4) - k))
  else if k = 2 * (m / 4) then vsmul (-1) (unitV 0)
  else if k < 3 * (m / 4) then vsmul (-1) (unitV (k - 2 * (m / 4)))
  else if k = 3 * (m / 4) then []
  else unitV (m - k)

lemma cos_tab {m : ℕ} (hm4 : m % 4 = 0) (hm0 : m ≠ 0) {k : ℕ} (hk : k < m) :
    Real.cos (2 * π * k / m) = evA (β m) (tabV m k) 0 := by
  set n := m / 4 with hn
  have hmn : (m : ℝ) = 4 * n := by
    have : m = 4 * n := by omega
    rw [this]; push_cast; ring
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have hx : ∀ y : ℝ, 2 * π * y / m = π / 2 * (y / n) := fun y => by
    rw [hmn]; field_simp; ring
  unfold tabV
  simp only [← hn]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [evA_unit]; simp [β]
  · rw [evA_nil, h2, hx]; field_simp; exact Real.cos_pi_div_two
  · rw [evA_vsmul, evA_unit, β, zero_add, Nat.cast_sub (by omega), hx, hx]
    push_cast
    rw [show π / 2 * ((2 * n - k) / n) = π - π / 2 * (k / n) by field_simp, Real.cos_pi_sub]
    ring
  · rw [evA_vsmul, evA_unit, β, h4, hx]
    push_cast
    rw [show π / 2 * (2 * n / n) = π by field_simp]
    simp
  · rw [evA_vsmul, evA_unit, β, zero_add, Nat.cast_sub (by omega), hx, hx]
    push_cast
    rw [show π / 2 * ((k - 2 * n) / n) = π / 2 * (k / n) - π by field_simp,
      Real.cos_sub_pi]
    ring
  · rw [evA_nil, h6, hx]
    push_cast
    rw [show π / 2 * (3 * n / n) = π / 2 + π by field_simp; ring, Real.cos_add_pi,
      Real.cos_pi_div_two]; simp
  · rw [evA_unit, β, zero_add, Nat.cast_sub hk.le, hx, hx]
    rw [show π / 2 * ((m - k) / n) = 2 * π - π / 2 * (k / n) by rw [hmn]; field_simp; ring,
      Real.cos_two_pi_sub]

/-! ### `ζ_m` -/

/-- `ζ_m = e^{2πi/m}`. -/
def ζ (m : ℕ) : ℂ := cexp (2 * π * I / (m : ℕ))

lemma ζ_prim {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (ζ m) m := Complex.isPrimitiveRoot_exp m hm

lemma ζ_norm {m : ℕ} (hm : m ≠ 0) : ‖ζ m‖ = 1 := (ζ_prim hm).norm'_eq_one hm

lemma ζ_pow_exp (m k : ℕ) : ζ m ^ k = cexp (((2 * π * k / m : ℝ)) * I) := by
  rw [ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma ζ_pow_re {m : ℕ} (hm4 : m % 4 = 0) (hm : m ≠ 0) (k : ℕ) :
    (ζ m ^ k).re = evA (β m) (tabV m (k % m)) 0 := by
  have hk : ζ m ^ k = ζ m ^ (k % m) := by
    conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, (ζ_prim hm).pow_eq_one, one_pow,
      one_mul]
  rw [hk, ζ_pow_exp, Complex.exp_ofReal_mul_I_re]
  exact cos_tab hm4 hm (Nat.mod_lt _ (Nat.pos_of_ne_zero hm))

lemma ζ_half {m : ℕ} (hm4 : m % 4 = 0) (hm : m ≠ 0) : ζ m ^ (m / 2) = -1 := by
  rw [ζ_pow_exp]
  have h2 : ((m / 2 : ℕ) : ℝ) = m / 2 := by
    rw [Nat.cast_div (by omega) (by norm_num)]; norm_num
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [h2, show 2 * π * ((m : ℝ) / 2) / m = π by field_simp]
  exact Complex.exp_pi_mul_I

lemma ζ_pow_re_pos {m : ℕ} (hm4 : m % 4 = 0) (hm : m ≠ 0) {t : ℕ}
    (ht : t < m / 4 ∨ (3 * (m / 4) < t ∧ t < m)) : 0 < (ζ m ^ t).re := by
  rw [ζ_pow_exp, Complex.exp_ofReal_mul_I_re]
  set n := m / 4 with hn
  have hmn : (m : ℝ) = 4 * n := by
    have : m = 4 * n := by omega
    rw [this]; push_cast; ring
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  rcases ht with ht | ⟨ht1, ht2⟩
  · apply Real.cos_pos_of_mem_Ioo
    have htn : (t : ℝ) < n := by exact_mod_cast ht
    constructor
    · have : (0 : ℝ) ≤ 2 * π * t / m := by rw [hmn]; positivity
      linarith [Real.pi_pos]
    · rw [hmn, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  · rw [show 2 * π * (t : ℝ) / m = 2 * π - 2 * π * ((m - t : ℕ) : ℝ) / m by
      rw [Nat.cast_sub ht2.le]; field_simp; ring, Real.cos_two_pi_sub]
    apply Real.cos_pos_of_mem_Ioo
    have htn : ((m - t : ℕ) : ℝ) < n := by
      have : m - t < n := by omega
      exact_mod_cast this
    constructor
    · have : (0 : ℝ) ≤ 2 * π * ((m - t : ℕ) : ℝ) / m := by rw [hmn]; positivity
      linarith [Real.pi_pos]
    · rw [hmn, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

/-! ### Characters mod `q` -/

section Classify
variable {q : ℕ} [NeZero q] {m : ℕ}

lemma e_cases (hm4 : m % 4 = 0) (hm : m ≠ 0) (χ : DirichletCharacter ℂ q) :
    ∃ ea < 2, χ (-1) = ζ m ^ (m / 2 * ea) := by
  have h2 : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have h : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨0, by norm_num, by simp [sub_eq_zero.1 h]⟩
  · exact ⟨1, by norm_num, by
      rw [mul_one, ζ_half hm4 hm]; exact eq_neg_of_add_eq_zero_left h⟩

lemma u_cases (hm : m ≠ 0) (h5 : (5 : ZMod q) ^ m = 1) (χ : DirichletCharacter ℂ q) :
    ∃ j < m, χ 5 = ζ m ^ j := by
  have h8 : χ 5 ^ m = 1 := by rw [← map_pow, h5, map_one]
  haveI : NeZero m := ⟨hm⟩
  obtain ⟨i, hi, hζ⟩ := (ζ_prim hm).eq_pow_of_pow_eq_one h8
  exact ⟨i, hi, hζ.symm⟩

lemma hval (aI bI : ℕ → ℕ)
    (hres : ∀ r < q, r % 2 = 1 → ((r : ℕ) : ZMod q) = (-1) ^ aI r * 5 ^ bI r)
    (heven : ∀ r < q, r % 2 = 0 → ((r : ℕ) : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0)
    (hhalf : ((q / 2 : ℕ) : ZMod q) ≠ 0)
    (χ : DirichletCharacter ℂ q) {ea j : ℕ} (he : χ (-1) = ζ m ^ (m / 2 * ea))
    (hu : χ 5 = ζ m ^ j) (k : ℕ) : χ k =
      if k % q % 2 = 1 then ζ m ^ (m / 2 * ea * aI (k % q) + j * bI (k % q)) else 0 := by
  have hk : ((k : ℕ) : ZMod q) = ((k % q : ℕ) : ZMod q) := (ZMod.natCast_mod k q).symm
  rw [hk]
  have hr : k % q < q := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))
  generalize k % q = r at hr ⊢
  split_ifs with h
  · rw [hres r hr h, map_mul, map_pow, map_pow, he, hu, ← pow_mul, ← pow_mul, ← pow_add]
  · exact χ.map_nonunit (fun hu' => hhalf (hu'.mul_right_eq_zero.1 (heven r hr (by omega))))

/-- Coefficient vector of `Re (ζ_m^t χ(r))`. -/
def Tv (m : ℕ) (aI bI : ℕ → ℕ) (ea j t r : ℕ) : V :=
  if r % 2 = 1 then tabV m ((t + (m / 2 * ea * aI r + j * bI r)) % m) else []

lemma hf (hm4 : m % 4 = 0) (hm : m ≠ 0) (aI bI : ℕ → ℕ)
    (hres : ∀ r < q, r % 2 = 1 → ((r : ℕ) : ZMod q) = (-1) ^ aI r * 5 ^ bI r)
    (heven : ∀ r < q, r % 2 = 0 → ((r : ℕ) : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0)
    (hhalf : ((q / 2 : ℕ) : ZMod q) ≠ 0)
    (χ : DirichletCharacter ℂ q) {ea j : ℕ} (he : χ (-1) = ζ m ^ (m / 2 * ea))
    (hu : χ 5 = ζ m ^ j) (t k : ℕ) :
    (ζ m ^ t * χ k).re = evA (β m) (Tv m aI bI ea j t (k % q)) 0 := by
  rw [hval aI bI hres heven hhalf χ he hu k]
  unfold Tv
  split_ifs
  · rw [← pow_add, ζ_pow_re hm4 hm]
  · simp [evA]

lemma one_of (hq2 : 2 ∣ q) (aI bI : ℕ → ℕ)
    (hres : ∀ r < q, r % 2 = 1 → ((r : ℕ) : ZMod q) = (-1) ^ aI r * 5 ^ bI r)
    (heven : ∀ r < q, r % 2 = 0 → ((r : ℕ) : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0)
    (hhalf : ((q / 2 : ℕ) : ZMod q) ≠ 0) (χ : DirichletCharacter ℂ q)
    (he : χ (-1) = ζ m ^ (m / 2 * 0)) (hu : χ 5 = ζ m ^ 0) : χ = 1 := by
  refine MulChar.ext fun a => ?_
  rw [MulChar.one_apply_coe]
  have hv : ((a : ZMod q).val : ZMod q) = (a : ZMod q) := ZMod.natCast_zmod_val _
  have hcop : Nat.Coprime (a : ZMod q).val q := by
    rw [← ZMod.isUnit_iff_coprime, hv]; exact a.isUnit
  have hodd : (a : ZMod q).val % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ (a : ZMod q).val := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 : 2 ∣ Nat.gcd (a : ZMod q).val q := Nat.dvd_gcd hd hq2
    rw [hcop.gcd_eq_one] at h2
    norm_num at h2
  rw [← hv, hval aI bI hres heven hhalf χ he hu, Nat.mod_eq_of_lt (ZMod.val_lt (a : ZMod q)),
    if_pos hodd]
  simp

end Classify

/-! ### Tables computed by the kernel -/

/-- All entries zero. -/
def Zr (v : V) : Bool := v.all (· == 0)

/-- Difference. -/
def dif (v w : V) : V := vadd v (vsmul (-1) w)

lemma evA_dif (β : ℕ → ℝ) (v w : V) (i : ℕ) : evA β (dif v w) i = evA β v i - evA β w i := by
  rw [dif, evA_vadd, evA_vsmul]; push_cast; ring

lemma eq_of_Zr {β : ℕ → ℝ} {v w : V} (h : Zr (dif v w) = true) : evA β v 0 = evA β w 0 := by
  have := evA_zeros β (dif v w) 0 h
  rw [evA_dif] at this; linarith

lemma zero_of_Zr {β : ℕ → ℝ} {v : V} (h : Zr v = true) : evA β v 0 = 0 := evA_zeros β v 0 h

/-- Running sums. -/
def accum (G : ℕ → V) : V → ℕ → ℕ → List V
  | _, _, 0 => []
  | acc, r, n + 1 => acc :: accum G (vadd acc (G r)) (r + 1) n

section Tables
variable (T : ℕ → V) (P : ℕ)

/-- Partial sums over one period. -/
def TA (r : ℕ) : V := (accum (fun r => T (r + 1)) [] 0 P).getD r []

/-- First moments over one period. -/
def TC (r : ℕ) : V := (accum (TA T P) [] 0 P).getD r []

/-- Drift of the first moment. -/
def c1 : V := vadd (TC T P (P - 1)) (TA T P (P - 1))

/-- Second moments over one period. -/
def TD (r : ℕ) : V :=
  (accum (fun r => vadd (vadd (TC T P r) (TC T P r)) (TA T P r)) [] 0 P).getD r []

/-- Quadratic coefficient. -/
def GG : V := vsmul P (c1 T P)

/-- Linear coefficient. -/
def E (r : ℕ) : V :=
  vadd (dif (vadd (vadd (TD T P (P - 1)) (vadd (TC T P (P - 1)) (TC T P (P - 1))))
    (TA T P (P - 1))) (GG T P)) (vsmul (2 * r) (c1 T P))

/-- The recurrences, as vector identities. -/
def Rel : Prop :=
  Zr (TA T P 0) = true ∧
  (∀ r < P, Zr (dif (TA T P ((r + 1) % P)) (vadd (TA T P r) (T ((r + 1) % P)))) = true) ∧
  Zr (TC T P 0) = true ∧
  (∀ r < P, Zr (dif (vadd (TC T P ((r + 1) % P)) (if r + 1 = P then c1 T P else []))
      (vadd (TC T P r) (TA T P r))) = true) ∧
  Zr (TD T P 0) = true ∧
  (∀ r < P, Zr (dif (vadd (TD T P ((r + 1) % P))
      (if r + 1 = P then vadd (E T P ((r + 1) % P)) (GG T P) else []))
      (vadd (vadd (TD T P r) (vadd (TC T P r) (TC T P r))) (TA T P r))) = true ∧
    Zr (dif (vadd (E T P ((r + 1) % P)) (if r + 1 = P then vadd (GG T P) (GG T P) else []))
      (vadd (E T P r) (vadd (c1 T P) (c1 T P)))) = true)

instance : Decidable (Rel T P) := by unfold Rel; infer_instance

/-- The order-two Bernstein conditions. -/
def Pos (Lb Ub : ℕ → ℤ) (M : ℤ) : Prop :=
  (∀ r < P, (0 ≤ posA Lb Ub (TD T P r) 0 ∧ nrmA (TD T P r) ≤ M) ∧
    (0 ≤ posA Lb Ub (E T P r) 0 ∧ nrmA (E T P r) ≤ M) ∧
    (0 ≤ posA Lb Ub (vadd (TD T P r) (TC T P r)) 0 ∧ nrmA (vadd (TD T P r) (TC T P r)) ≤ M) ∧
    (0 ≤ posA Lb Ub (vadd (E T P r) (c1 T P)) 0 ∧ nrmA (vadd (E T P r) (c1 T P)) ≤ M)) ∧
  (0 ≤ posA Lb Ub (GG T P) 0 ∧ nrmA (GG T P) ≤ M)

instance (Lb Ub : ℕ → ℤ) (M : ℤ) : Decidable (Pos T P Lb Ub M) := by unfold Pos; infer_instance

end Tables

/-! ### From tables to moments -/

lemma step_mod {P : ℕ} (hP : 0 < P) (n : ℕ) :
    (n % P + 1 = P → (n + 1) % P = 0 ∧ (n + 1) / P = n / P + 1) ∧
    (n % P + 1 ≠ P → (n + 1) % P = n % P + 1 ∧ (n + 1) / P = n / P) := by
  have hlt := Nat.mod_lt n hP
  have hdm := Nat.div_add_mod n P
  constructor
  · intro h
    have e : n + 1 = P * (n / P + 1) := by rw [mul_add, mul_one]; omega
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hP]
    exact ⟨rfl, rfl⟩
  · intro h
    have h' : n % P + 1 < P := by omega
    have e : n + 1 = (n % P + 1) + P * (n / P) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h', Nat.add_mul_div_left _ _ hP,
      Nat.div_eq_of_lt h', zero_add]
    exact ⟨rfl, rfl⟩

lemma AF_succ (f : ℕ → ℝ) (n : ℕ) : AF f (n + 1) = AF f n + f (n + 1) := by
  simp only [AF]; rw [Finset.sum_Icc_succ_top (by omega)]

lemma S1_succ (f : ℕ → ℝ) (n : ℕ) : S1 f (n + 1) = S1 f n + AF f n := by
  unfold S1 AF
  rw [Finset.sum_Icc_succ_top (by omega),
    show ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 0 from sub_self _, mul_zero, add_zero,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by push_cast; ring

section Moments
variable {β : ℕ → ℝ} {f : ℕ → ℝ} {P : ℕ}

lemma AF_eq (hP : 0 < P) {T TA' : ℕ → V} (hf : ∀ k, f k = evA β (T (k % P)) 0)
    (hA0 : evA β (TA' 0) 0 = 0)
    (hA : ∀ r < P, evA β (TA' ((r + 1) % P)) 0 = evA β (TA' r) 0 + evA β (T ((r + 1) % P)) 0)
    (n : ℕ) : AF f n = evA β (TA' (n % P)) 0 := by
  induction n with
  | zero => simp [AF, hA0]
  | succ n ih =>
    rw [AF_succ, ih, hf, ← Nat.mod_add_mod n P 1, hA (n % P) (Nat.mod_lt _ hP)]

lemma S1_eq (hP : 0 < P) {TA' TC' : ℕ → V} {c : V}
    (hA : ∀ n, AF f n = evA β (TA' (n % P)) 0) (hC0 : evA β (TC' 0) 0 = 0)
    (hC : ∀ r < P, evA β (TC' ((r + 1) % P)) 0 + (if r + 1 = P then evA β c 0 else 0) =
      evA β (TC' r) 0 + evA β (TA' r) 0) (n : ℕ) :
    S1 f n = evA β (TC' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β c 0 := by
  induction n with
  | zero => simp [S1, hC0]
  | succ n ih =>
    rw [S1_succ, ih, hA]
    have h := hC (n % P) (Nat.mod_lt _ hP)
    by_cases hw : n % P + 1 = P
    · obtain ⟨e1, e2⟩ := (step_mod hP n).1 hw
      rw [if_pos hw, Nat.mod_add_mod, e1] at h
      rw [e1, e2]; push_cast; linarith
    · obtain ⟨e1, e2⟩ := (step_mod hP n).2 hw
      rw [if_neg hw, Nat.mod_add_mod, e1] at h
      rw [e1, e2]; linarith

lemma S2_eq (hP : 0 < P) {TA' TC' TD' E' : ℕ → V} {c G : V}
    (hA : ∀ n, AF f n = evA β (TA' (n % P)) 0)
    (hS1 : ∀ n, S1 f n = evA β (TC' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β c 0)
    (hD0 : evA β (TD' 0) 0 = 0)
    (hD : ∀ r < P, evA β (TD' ((r + 1) % P)) 0 +
        (if r + 1 = P then evA β (E' ((r + 1) % P)) 0 + evA β G 0 else 0) =
        evA β (TD' r) 0 + 2 * evA β (TC' r) 0 + evA β (TA' r) 0 ∧
      evA β (E' ((r + 1) % P)) 0 + (if r + 1 = P then 2 * evA β G 0 else 0) =
        evA β (E' r) 0 + 2 * evA β c 0) (n : ℕ) :
    S2 f n = evA β (TD' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β (E' (n % P)) 0 +
      ((n / P : ℕ) : ℝ) ^ 2 * evA β G 0 := by
  induction n with
  | zero => simp [S2, hD0]
  | succ n ih =>
    rw [S2_succ, ih, hS1, hA]
    obtain ⟨h1, h2⟩ := hD (n % P) (Nat.mod_lt _ hP)
    rw [Nat.mod_add_mod] at h1 h2
    by_cases hw : n % P + 1 = P
    · obtain ⟨e1, e2⟩ := (step_mod hP n).1 hw
      rw [if_pos hw, e1] at h1 h2
      rw [e1, e2]; push_cast
      linear_combination -(h1 + ((n / P : ℕ) : ℝ) * h2)
    · obtain ⟨e1, e2⟩ := (step_mod hP n).2 hw
      rw [if_neg hw, e1] at h1 h2
      rw [e1, e2]
      linear_combination -(h1 + ((n / P : ℕ) : ℝ) * h2)

end Moments

/-! ### Order-two bounds -/

section Bounds
variable {β : ℕ → ℝ} {Lb Ub : ℕ → ℤ} {D : ℝ}

lemma ev_nonneg (hD : 0 < D) (hb : ∀ i, (Lb i : ℝ) / D ≤ β i ∧ β i ≤ Ub i / D) {X : V}
    (h : 0 ≤ posA Lb Ub X 0) : 0 ≤ evA β X 0 :=
  le_trans (div_nonneg (by exact_mod_cast h) hD.le) (posA_le β Lb Ub hD hb X 0)

lemma quad_boundsA (hβ : ∀ i, |β i| ≤ 1) (hD : 0 < D)
    (hb : ∀ i, (Lb i : ℝ) / D ≤ β i ∧ β i ≤ Ub i / D) {M : ℤ} {X Y Z : V}
    (hX : 0 ≤ posA Lb Ub X 0 ∧ nrmA X ≤ M) (hY : 0 ≤ posA Lb Ub Y 0 ∧ nrmA Y ≤ M)
    (hZ : 0 ≤ posA Lb Ub Z 0 ∧ nrmA Z ≤ M) {q n : ℝ} (hq : 0 ≤ q) (hqn : q ≤ n) :
    0 ≤ evA β X 0 + q * evA β Y 0 + q ^ 2 * evA β Z 0 ∧
      evA β X 0 + q * evA β Y 0 + q ^ 2 * evA β Z 0 ≤ M * (n + 1) ^ 2 := by
  have hx := ev_nonneg hD hb hX.1
  have hy := ev_nonneg hD hb hY.1
  have hz := ev_nonneg hD hb hZ.1
  have hx' : evA β X 0 ≤ M := (evA_le_nrm β hβ X 0).trans (by exact_mod_cast hX.2)
  have hy' : evA β Y 0 ≤ M := (evA_le_nrm β hβ Y 0).trans (by exact_mod_cast hY.2)
  have hz' : evA β Z 0 ≤ M := (evA_le_nrm β hβ Z 0).trans (by exact_mod_cast hZ.2)
  have hM : (0 : ℝ) ≤ M := hx.trans hx'
  constructor
  · positivity
  · have e1 := mul_le_mul_of_nonneg_left hy' hq
    have e2 := mul_le_mul_of_nonneg_left hz' (sq_nonneg q)
    have e3 : q + q ^ 2 ≤ 2 * n + n ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e3 hM]

lemma H2_bounds {f : ℕ → ℝ} {P : ℕ} (hβ : ∀ i, |β i| ≤ 1) (hD : 0 < D)
    (hb : ∀ i, (Lb i : ℝ) / D ≤ β i ∧ β i ≤ Ub i / D) {TC' TD' E' : ℕ → V} {c G : V} {M : ℤ}
    (hS1 : ∀ n, S1 f n = evA β (TC' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β c 0)
    (hS2 : ∀ n, S2 f n = evA β (TD' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β (E' (n % P)) 0 +
      ((n / P : ℕ) : ℝ) ^ 2 * evA β G 0) (hP : 0 < P)
    (hpos : ∀ r < P, (0 ≤ posA Lb Ub (TD' r) 0 ∧ nrmA (TD' r) ≤ M) ∧
      (0 ≤ posA Lb Ub (E' r) 0 ∧ nrmA (E' r) ≤ M) ∧
      (0 ≤ posA Lb Ub (vadd (TD' r) (TC' r)) 0 ∧ nrmA (vadd (TD' r) (TC' r)) ≤ M) ∧
      (0 ≤ posA Lb Ub (vadd (E' r) c) 0 ∧ nrmA (vadd (E' r) c) ≤ M))
    (hG : 0 ≤ posA Lb Ub G 0 ∧ nrmA G ≤ M) (v : ℝ) :
    0 ≤ H2 f v ∧ H2 f v ≤ 9 * M * Real.exp (2 * v) := by
  have hdiv : ∀ n : ℕ, ((n / P : ℕ) : ℝ) ≤ n := fun n => by exact_mod_cast Nat.div_le_self n P
  have ha : ∀ n : ℕ, 0 ≤ S2 f n ∧ S2 f n ≤ M * ((n : ℝ) + 1) ^ 2 := fun n => by
    obtain ⟨h1, h2, -, -⟩ := hpos (n % P) (Nat.mod_lt _ hP)
    rw [hS2]
    exact quad_boundsA hβ hD hb h1 h2 hG (Nat.cast_nonneg _) (hdiv n)
  have hb' : ∀ n : ℕ, 0 ≤ S2 f n + S1 f n ∧ S2 f n + S1 f n ≤ M * ((n : ℝ) + 1) ^ 2 :=
    fun n => by
    obtain ⟨-, -, h3, h4⟩ := hpos (n % P) (Nat.mod_lt _ hP)
    have := quad_boundsA hβ hD hb h3 h4 hG (Nat.cast_nonneg (n / P)) (hdiv n)
    rw [hS2, hS1]
    simp only [evA_vadd] at this
    constructor <;> nlinarith [this.1, this.2]
  have hM0 : (0 : ℝ) ≤ M :=
    (ev_nonneg hD hb hG.1).trans ((evA_le_nrm β hβ G 0).trans (by exact_mod_cast hG.2))
  set n := ⌊Real.exp v⌋₊ with hn
  set θ := Real.exp v - n with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [Nat.floor_le (Real.exp_pos v).le]
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [Nat.lt_floor_add_one (Real.exp v)]
  rw [H2_formula]
  rcases Nat.eq_zero_or_pos n with hn0 | hnp
  · have : S2 f n = 0 ∧ S1 f n = 0 ∧ AF f n = 0 := by rw [hn0]; simp [S2, S1, AF]
    rw [this.1, this.2.1, this.2.2]
    simp only [mul_zero, add_zero, le_refl, true_and]
    positivity
  obtain ⟨a0, a1⟩ := ha n
  obtain ⟨b0, b1⟩ := hb' n
  obtain ⟨c0, c1'⟩ := ha (n + 1)
  rw [S2_succ] at c0 c1'
  push_cast at c1'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnp
  have hnx : (n : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hbig : M * ((n : ℝ) + 1 + 1) ^ 2 ≤ 9 * M * Real.exp (2 * v) := by
    rw [AegisOmega.OrderTwo.exp_two_mul]
    have : ((n : ℝ) + 1 + 1) ^ 2 ≤ 9 * (Real.exp v * Real.exp v) := by nlinarith
    nlinarith
  have hbern : S2 f n + 2 * θ * S1 f n + θ ^ 2 * AF f n =
      S2 f n * (1 - θ) ^ 2 + 2 * (S2 f n + S1 f n) * θ * (1 - θ) +
        (S2 f n + 2 * S1 f n + AF f n) * θ ^ 2 := by ring
  rw [hbern]
  have p1 : 0 ≤ (1 - θ) ^ 2 := sq_nonneg _
  have p2 : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 (by linarith)
  have p3 : 0 ≤ θ ^ 2 := sq_nonneg _
  have hU : M * ((n : ℝ) + 1) ^ 2 ≤ M * ((n : ℝ) + 1 + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hM0
  constructor
  · positivity
  · have hsum : (1 - θ) ^ 2 + 2 * (θ * (1 - θ)) + θ ^ 2 = 1 := by ring
    nlinarith [mul_le_mul_of_nonneg_right a1 p1, mul_le_mul_of_nonneg_right b1 p2,
      mul_le_mul_of_nonneg_right c1' p3, mul_le_mul_of_nonneg_right hU p1,
      mul_le_mul_of_nonneg_right hU p2]

end Bounds

/-! ### Interval bounds for `β` -/

/-- Doubling chain: `cos (2y) = 2 cos² y - 1`, rounded outward to `ℤ / D`. -/
def chk (D : ℤ) : ℤ → ℤ → List (ℤ × ℤ) → ℤ → ℤ → Bool
  | l, u, [], L, U => decide (L ≤ l ∧ u ≤ U)
  | l, u, p :: c, L, U =>
    decide (0 ≤ l ∧ p.1 * D ≤ 2 * l * l - D * D ∧ 2 * u * u - D * D ≤ p.2 * D) &&
      chk D p.1 p.2 c L U

lemma chk_sound {D : ℤ} (hD : 0 < D) : ∀ (c : List (ℤ × ℤ)) (l u L U : ℤ) (y : ℝ),
    (l : ℝ) / D ≤ Real.cos y → Real.cos y ≤ (u : ℝ) / D → chk D l u c L U = true →
    (L : ℝ) / D ≤ Real.cos (2 ^ c.length * y) ∧ Real.cos (2 ^ c.length * y) ≤ (U : ℝ) / D
  | [], l, u, L, U, y, hl, hu, h => by
    simp only [chk, decide_eq_true_eq] at h
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    simp only [List.length_nil, pow_zero, one_mul]
    exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast h.1) hD'.le).trans hl,
      hu.trans (div_le_div_of_nonneg_right (by exact_mod_cast h.2) hD'.le)⟩
  | p :: c, l, u, L, U, y, hl, hu, h => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1, h2⟩, hr⟩ := h
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have hl0 : (0 : ℝ) ≤ l / D := div_nonneg (by exact_mod_cast h0) hD'.le
    have hc0 : 0 ≤ Real.cos y := hl0.trans hl
    have hsq1 : ((l : ℝ) / D) ^ 2 ≤ Real.cos y ^ 2 := pow_le_pow_left₀ hl0 hl 2
    have hsq2 : Real.cos y ^ 2 ≤ ((u : ℝ) / D) ^ 2 := pow_le_pow_left₀ hc0 hu 2
    have h1' : (p.1 : ℝ) * D ≤ 2 * l * l - D * D := by exact_mod_cast h1
    have h2' : 2 * (u : ℝ) * u - D * D ≤ p.2 * D := by exact_mod_cast h2
    have el : (2 * ((l : ℝ) / D) ^ 2 - 1) * D * D = 2 * l * l - D * D := by
      field_simp
    have eu : (2 * ((u : ℝ) / D) ^ 2 - 1) * D * D = 2 * u * u - D * D := by
      field_simp
    have hl' : (p.1 : ℝ) / D ≤ Real.cos (2 * y) := by
      rw [Real.cos_two_mul, div_le_iff₀ hD']
      have : (p.1 : ℝ) ≤ (2 * ((l : ℝ) / D) ^ 2 - 1) * D :=
        le_of_mul_le_mul_right (by rw [el]; exact h1') hD'
      nlinarith
    have hu' : Real.cos (2 * y) ≤ (p.2 : ℝ) / D := by
      rw [Real.cos_two_mul, le_div_iff₀ hD']
      have : (2 * ((u : ℝ) / D) ^ 2 - 1) * D ≤ p.2 :=
        le_of_mul_le_mul_right (by rw [eu]; exact h2') hD'
      nlinarith
    have := chk_sound hD c p.1 p.2 L U (2 * y) hl' hu' hr
    rw [List.length_cons, pow_succ, mul_assoc]
    exact this

/-- Last pair of a chain. -/
def lastP : ℤ × ℤ → List (ℤ × ℤ) → ℤ × ℤ
  | p, [] => p
  | _, p :: c => lastP p c

/-- `π` to twenty digits. -/
def piLo : ℕ := 314159265358979323846
/-- `π` to twenty digits, rounded up. -/
def piHi : ℕ := 314159265358979323847

lemma pi_bounds : (piLo : ℝ) / 10 ^ 20 < π ∧ π < (piHi : ℝ) / 10 ^ 20 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · unfold piLo; norm_num at h1 ⊢; linarith
  · unfold piHi; norm_num at h2 ⊢; linarith

/-- Start of a chain: Taylor bound for `cos x`, `x = 2πi/(m 2^r)`. -/
def startOK (m r : ℕ) (D : ℤ) (i : ℕ) (l u : ℤ) : Bool :=
  let N : ℤ := (10 ^ 20 * m * 2 ^ r : ℕ)
  let a : ℤ := (2 * piLo * i : ℕ)
  let b : ℤ := (2 * piHi * i : ℕ)
  decide (b ≤ N ∧ l * (96 * N ^ 4) ≤ D * (96 * N ^ 4 - 48 * b ^ 2 * N ^ 2 - 5 * b ^ 4) ∧
    D * (96 * N ^ 4 - 48 * a ^ 2 * N ^ 2 + 5 * b ^ 4) ≤ u * (96 * N ^ 4))

lemma cos_start {x xl xu : ℝ} (h0 : 0 ≤ xl) (h1 : xl ≤ x) (h2 : x ≤ xu) (h3 : xu ≤ 1) :
    1 - xu ^ 2 / 2 - xu ^ 4 * (5 / 96) ≤ Real.cos x ∧
      Real.cos x ≤ 1 - xl ^ 2 / 2 + xu ^ 4 * (5 / 96) := by
  have hx0 : 0 ≤ x := h0.trans h1
  have hx : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have hb := Real.cos_bound hx
  rw [abs_of_nonneg hx0] at hb
  rw [abs_le] at hb
  have e4 : x ^ 4 ≤ xu ^ 4 := pow_le_pow_left₀ hx0 h2 4
  have e2 : x ^ 2 ≤ xu ^ 2 := pow_le_pow_left₀ hx0 h2 2
  have e2' : xl ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h1 2
  constructor <;> nlinarith [hb.1, hb.2]

lemma start_sound {m r : ℕ} (hm : m ≠ 0) {D : ℤ} (hD : 0 < D) {i : ℕ} {l u : ℤ}
    (h : startOK m r D i l u = true) :
    (l : ℝ) / D ≤ Real.cos (2 * π * i / (m * 2 ^ r)) ∧
      Real.cos (2 * π * i / (m * 2 ^ r)) ≤ (u : ℝ) / D := by
  simp only [startOK, decide_eq_true_eq] at h
  obtain ⟨hbN, hlo, hhi⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  generalize hNn : 10 ^ 20 * m * 2 ^ r = Nn at hbN hlo hhi
  generalize han : 2 * piLo * i = an at hhi
  generalize hbn : 2 * piHi * i = bn at hbN hlo hhi
  have hNpos : 0 < Nn := by
    rw [← hNn]; exact Nat.mul_pos (Nat.mul_pos (by positivity) hm0) (by positivity)
  have hNr : (Nn : ℝ) = 10 ^ 20 * m * 2 ^ r := by rw [← hNn]; push_cast; ring
  have har : (an : ℝ) = 2 * piLo * i := by rw [← han]; push_cast; ring
  have hbr : (bn : ℝ) = 2 * piHi * i := by rw [← hbn]; push_cast; ring
  have hN0 : (0 : ℝ) < Nn := by exact_mod_cast hNpos
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hbN' : (bn : ℝ) ≤ Nn := by exact_mod_cast hbN
  have hlo' : (l : ℝ) * (96 * (Nn : ℝ) ^ 4) ≤
      D * (96 * (Nn : ℝ) ^ 4 - 48 * (bn : ℝ) ^ 2 * (Nn : ℝ) ^ 2 - 5 * (bn : ℝ) ^ 4) := by
    have := (Int.cast_le (R := ℝ)).2 hlo; push_cast at this; linarith
  have hhi' : (D : ℝ) * (96 * (Nn : ℝ) ^ 4 - 48 * (an : ℝ) ^ 2 * (Nn : ℝ) ^ 2 +
      5 * (bn : ℝ) ^ 4) ≤ u * (96 * (Nn : ℝ) ^ 4) := by
    have := (Int.cast_le (R := ℝ)).2 hhi; push_cast at this; linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hxe : 2 * π * i / (m * 2 ^ r) = 2 * π * i * 10 ^ 20 / Nn := by
    rw [hNr]; field_simp
  have hi0 : (0 : ℝ) ≤ 2 * i := by positivity
  have hxl : (an : ℝ) / Nn ≤ 2 * π * i / (m * 2 ^ r) := by
    rw [hxe]
    apply div_le_div_of_nonneg_right _ hN0.le
    have hp := pi_bounds.1
    rw [div_lt_iff₀ (by norm_num)] at hp
    rw [har]; nlinarith [mul_le_mul_of_nonneg_left hp.le hi0]
  have hxu : 2 * π * i / (m * 2 ^ r) ≤ (bn : ℝ) / Nn := by
    rw [hxe]
    apply div_le_div_of_nonneg_right _ hN0.le
    have hp := pi_bounds.2
    rw [lt_div_iff₀ (by norm_num)] at hp
    rw [hbr]; nlinarith [mul_le_mul_of_nonneg_left hp.le hi0]
  have hxl0 : (0 : ℝ) ≤ (an : ℝ) / Nn := by positivity
  have hxu1 : (bn : ℝ) / Nn ≤ 1 := (div_le_one hN0).2 hbN'
  obtain ⟨c1, c2⟩ := cos_start hxl0 hxl hxu hxu1
  have eL : 1 - ((bn : ℝ) / Nn) ^ 2 / 2 - ((bn : ℝ) / Nn) ^ 4 * (5 / 96) =
      (96 * (Nn : ℝ) ^ 4 - 48 * (bn : ℝ) ^ 2 * (Nn : ℝ) ^ 2 - 5 * (bn : ℝ) ^ 4) /
        (96 * (Nn : ℝ) ^ 4) := by
    field_simp; ring
  have eU : 1 - ((an : ℝ) / Nn) ^ 2 / 2 + ((bn : ℝ) / Nn) ^ 4 * (5 / 96) =
      (96 * (Nn : ℝ) ^ 4 - 48 * (an : ℝ) ^ 2 * (Nn : ℝ) ^ 2 + 5 * (bn : ℝ) ^ 4) /
        (96 * (Nn : ℝ) ^ 4) := by
    field_simp; ring
  have hN4 : (0 : ℝ) < 96 * (Nn : ℝ) ^ 4 := by positivity
  rw [eL] at c1
  rw [eU] at c2
  constructor
  · refine le_trans ?_ c1
    rw [div_le_div_iff₀ hD' hN4]; linarith
  · refine c2.trans ?_
    rw [div_le_div_iff₀ hN4 hD']; linarith

/-- Lower bounds for `β`, read from the chains. -/
def LbF (cs : List (ℤ × ℤ × List (ℤ × ℤ))) (D : ℤ) (i : ℕ) : ℤ :=
  if i < cs.length then
    (lastP ((cs.getD i (0, 0, [])).1, (cs.getD i (0, 0, [])).2.1) (cs.getD i (0, 0, [])).2.2).1
  else -D

/-- Upper bounds for `β`, read from the chains. -/
def UbF (cs : List (ℤ × ℤ × List (ℤ × ℤ))) (D : ℤ) (i : ℕ) : ℤ :=
  if i < cs.length then
    (lastP ((cs.getD i (0, 0, [])).1, (cs.getD i (0, 0, [])).2.1) (cs.getD i (0, 0, [])).2.2).2
  else D

/-- Every chain starts correctly, has length `r` and ends at its last pair. -/
def BndOK (m r : ℕ) (D : ℤ) (cs : List (ℤ × ℤ × List (ℤ × ℤ))) : Prop :=
  ∀ i < cs.length, startOK m r D i (cs.getD i (0, 0, [])).1 (cs.getD i (0, 0, [])).2.1 = true ∧
    (cs.getD i (0, 0, [])).2.2.length = r ∧
    chk D (cs.getD i (0, 0, [])).1 (cs.getD i (0, 0, [])).2.1 (cs.getD i (0, 0, [])).2.2
      (LbF cs D i) (UbF cs D i) = true

instance (m r : ℕ) (D : ℤ) (cs : List (ℤ × ℤ × List (ℤ × ℤ))) : Decidable (BndOK m r D cs) := by
  unfold BndOK; infer_instance

lemma bnd_sound {m r : ℕ} (hm : m ≠ 0) {D : ℤ} (hD : 0 < D) {cs : List (ℤ × ℤ × List (ℤ × ℤ))}
    (h : BndOK m r D cs) (i : ℕ) :
    (LbF cs D i : ℝ) / D ≤ β m i ∧ β m i ≤ (UbF cs D i : ℝ) / D := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  by_cases hi : i < cs.length
  · obtain ⟨h1, h2, h3⟩ := h i hi
    have hs := start_sound hm hD h1
    have := chk_sound hD _ _ _ _ _ _ hs.1 hs.2 h3
    rw [h2] at this
    have e : (2 : ℝ) ^ r * (2 * π * i / (m * 2 ^ r)) = 2 * π * i / m := by
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      field_simp
    rw [e] at this
    exact this
  · have hb := abs_le.1 (β_abs m i)
    simp only [LbF, UbF, if_neg hi]
    push_cast
    rw [neg_div, div_self hD'.ne']
    exact ⟨hb.1, hb.2⟩

/-! ### The certificate theorem -/

lemma rel_real {β : ℕ → ℝ} {T : ℕ → V} {P : ℕ} (h : Rel T P) :
    evA β (TA T P 0) 0 = 0 ∧
    (∀ r < P, evA β (TA T P ((r + 1) % P)) 0 =
      evA β (TA T P r) 0 + evA β (T ((r + 1) % P)) 0) ∧
    evA β (TC T P 0) 0 = 0 ∧
    (∀ r < P, evA β (TC T P ((r + 1) % P)) 0 + (if r + 1 = P then evA β (c1 T P) 0 else 0) =
      evA β (TC T P r) 0 + evA β (TA T P r) 0) ∧
    evA β (TD T P 0) 0 = 0 ∧
    (∀ r < P, evA β (TD T P ((r + 1) % P)) 0 +
        (if r + 1 = P then evA β (E T P ((r + 1) % P)) 0 + evA β (GG T P) 0 else 0) =
        evA β (TD T P r) 0 + 2 * evA β (TC T P r) 0 + evA β (TA T P r) 0 ∧
      evA β (E T P ((r + 1) % P)) 0 + (if r + 1 = P then 2 * evA β (GG T P) 0 else 0) =
        evA β (E T P r) 0 + 2 * evA β (c1 T P) 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hif : ∀ (b : Prop) [Decidable b] (v : V),
      evA β (if b then v else []) 0 = if b then evA β v 0 else 0 := fun b _ v => by
    split_ifs <;> simp [evA]
  refine ⟨zero_of_Zr h1, fun r hr => ?_, zero_of_Zr h3, fun r hr => ?_, zero_of_Zr h5,
    fun r hr => ⟨?_, ?_⟩⟩
  · have := eq_of_Zr (β := β) (h2 r hr); rw [evA_vadd] at this; exact this
  · have := eq_of_Zr (β := β) (h4 r hr); rw [evA_vadd, evA_vadd, hif] at this; exact this
  · have := eq_of_Zr (β := β) (h6 r hr).1
    simp only [evA_vadd, hif] at this
    split_ifs at this ⊢ <;> linarith
  · have := eq_of_Zr (β := β) (h6 r hr).2
    simp only [evA_vadd, hif] at this
    split_ifs at this ⊢ <;> linarith

theorem LFunction_ne_zero_of_cert {q m : ℕ} [NeZero q] (hm4 : m % 4 = 0) (hm : m ≠ 0)
    (aI bI : ℕ → ℕ)
    (hres : ∀ r < q, r % 2 = 1 → ((r : ℕ) : ZMod q) = (-1) ^ aI r * 5 ^ bI r)
    (heven : ∀ r < q, r % 2 = 0 → ((r : ℕ) : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0)
    (hhalf : ((q / 2 : ℕ) : ZMod q) ≠ 0)
    {r : ℕ} {D : ℤ} (hD : 0 < D) {cs : List (ℤ × ℤ × List (ℤ × ℤ))} (hcs : BndOK m r D cs)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {ea j : ℕ}
    (he : χ (-1) = ζ m ^ (m / 2 * ea)) (hu : χ 5 = ζ m ^ j) {t : ℕ} {M : ℤ}
    (ht : t < m / 4 ∨ (3 * (m / 4) < t ∧ t < m))
    (hrel : Rel (Tv m aI bI ea j t) q)
    (hpos : Pos (Tv m aI bI ea j t) q (LbF cs D) (UbF cs D) M)
    {x : ℝ} (hx : 0 < x) : LFunction χ x ≠ 0 := by
  have hP : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hb := bnd_sound hm hD hcs
  set T := Tv m aI bI ea j t
  have hf' : ∀ k, (fun k : ℕ => (ζ m ^ t * χ k).re) k = evA (β m) (T (k % q)) 0 :=
    fun k => hf hm4 hm aI bI hres heven hhalf χ he hu t k
  obtain ⟨hA0, hA, hC0, hC, hD0, hDs⟩ := rel_real (β := β m) hrel
  have hS0 := AF_eq hP hf' hA0 hA
  have hS1 := S1_eq hP hS0 hC0 hC
  have hS2 := S2_eq hP hS0 hS1 hD0 hDs
  have hH := H2_bounds (β_abs m) hD' hb hS1 hS2 hP hpos.1 hpos.2
  exact LFunction_ne_zero_of_rot_riesz2 χ hχ (ζ m ^ t)
    (by rw [norm_pow, ζ_norm hm, one_pow]) (ζ_pow_re_pos hm4 hm ht) hH hx

/-- One character passes. -/
def CharOK (q m : ℕ) (aI bI : ℕ → ℕ) (cs : List (ℤ × ℤ × List (ℤ × ℤ))) (D : ℤ)
    (ea j t : ℕ) (M : ℤ) : Prop :=
  (t < m / 4 ∨ (3 * (m / 4) < t ∧ t < m)) ∧ Rel (Tv m aI bI ea j t) q ∧
    Pos (Tv m aI bI ea j t) q (LbF cs D) (UbF cs D) M

instance (q m : ℕ) (aI bI : ℕ → ℕ) (cs : List (ℤ × ℤ × List (ℤ × ℤ))) (D : ℤ)
    (ea j t : ℕ) (M : ℤ) : Decidable (CharOK q m aI bI cs D ea j t M) := by
  unfold CharOK; infer_instance

/-- Every character passes, is trivial, or is listed in `excl`. -/
def AllOK (q m : ℕ) (aI bI : ℕ → ℕ) (cs : List (ℤ × ℤ × List (ℤ × ℤ))) (D : ℤ)
    (cert : ℕ → ℕ → ℕ × ℤ) (excl : List (ℕ × ℕ)) : Prop :=
  ∀ ea < 2, ∀ j < m, (ea = 0 ∧ j = 0) ∨ (ea, j) ∈ excl ∨
    CharOK q m aI bI cs D ea j (cert ea j).1 (cert ea j).2

instance (q m : ℕ) (aI bI : ℕ → ℕ) (cs : List (ℤ × ℤ × List (ℤ × ℤ))) (D : ℤ)
    (cert : ℕ → ℕ → ℕ × ℤ) (excl : List (ℕ × ℕ)) :
    Decidable (AllOK q m aI bI cs D cert excl) := by
  unfold AllOK; infer_instance

/-- All characters mod `q` outside an explicit list. -/
theorem LFunction_ne_zero_of_certs {q m : ℕ} [NeZero q] (hm4 : m % 4 = 0) (hm : m ≠ 0)
    (hq2 : 2 ∣ q) (h5 : (5 : ZMod q) ^ m = 1) (aI bI : ℕ → ℕ)
    (hres : ∀ r < q, r % 2 = 1 → ((r : ℕ) : ZMod q) = (-1) ^ aI r * 5 ^ bI r)
    (heven : ∀ r < q, r % 2 = 0 → ((r : ℕ) : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0)
    (hhalf : ((q / 2 : ℕ) : ZMod q) ≠ 0)
    {r : ℕ} {D : ℤ} (hD : 0 < D) {cs : List (ℤ × ℤ × List (ℤ × ℤ))} (hcs : BndOK m r D cs)
    (cert : ℕ → ℕ → ℕ × ℤ) (excl : List (ℕ × ℕ))
    (hall : AllOK q m aI bI cs D cert excl)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hex : ∀ p ∈ excl, ¬(χ (-1) = ζ m ^ (m / 2 * p.1) ∧ χ 5 = ζ m ^ p.2))
    {x : ℝ} (hx : 0 < x) : LFunction χ x ≠ 0 := by
  obtain ⟨ea, hea, he⟩ := e_cases hm4 hm χ
  obtain ⟨j, hj, hu⟩ := u_cases hm h5 χ
  have h00 : ¬(ea = 0 ∧ j = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hχ (one_of hq2 aI bI hres heven hhalf χ he hu)
  have hnot : (ea, j) ∉ excl := fun hm' => hex _ hm' ⟨he, hu⟩
  obtain ⟨ht, hrel, hpos⟩ := ((hall ea hea j hj).resolve_left h00).resolve_left hnot
  exact LFunction_ne_zero_of_cert hm4 hm aI bI hres heven hhalf hD hcs χ hχ he hu ht hrel hpos hx

end

end AegisOmega.Cert

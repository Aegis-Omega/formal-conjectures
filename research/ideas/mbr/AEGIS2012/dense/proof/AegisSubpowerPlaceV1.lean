import AegisPlaceChoiceV1

/-!
# A subpower loss for the sparse places

The field selection below adapts Levent Alpöge's proof, readable edition by Anthropic, PBC.
Copyright 2026 Anthropic, PBC. Licensed under Apache-2.0.
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/New/Reduction/Data/Existence.lean and grh/src/New/Reduction/PrimeSums.lean.

For y = log x, the sparse set uses dimension ⌈y / √(y log y)⌉.
The prime windows keep a fixed dimension and the original scale.
-/

noncomputable section

namespace New
open Finset Real Filter NumberField ClassGroup

namespace Parameters

/-- The loss in the comparison of the two cardinalities, independent of ε. -/
def placeLoss (P : Parameters) (x : ℝ) : ℝ :=
  exp (6 * (100 + 99 * (P.q₀ : ℝ) * (P.d : ℝ)) * √(log x * log (log x)))

lemma placeLoss_pos (P : Parameters) (x : ℝ) : 0 < P.placeLoss x := exp_pos _

private lemma eventually_mul_sqrt_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, c * √(y * log y) ≤ δ * y := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.isLittleO_log_id_atTop.def (show 0 < (δ / c) ^ 2 by positivity)] with y hy h
  have hlog : log y ≤ (δ / c) ^ 2 * y := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hy] using (le_norm_self _).trans h
  calc
    c * √(y * log y) ≤ c * (δ / c * y) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact Real.sqrt_le_iff.2 ⟨by positivity,
        (mul_le_mul_of_nonneg_left hlog hy.le).trans_eq (by ring)⟩
    _ = δ * y := by field_simp

private lemma eventually_exp_sqrt_le_rpow {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, exp (c * √(log x * log (log x))) ≤ x ^ δ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually (eventually_mul_sqrt_le hc hδ)] with x hx h
  rw [← le_log_iff_exp_le (rpow_pos_of_pos hx _), log_rpow hx]
  exact h

/-- The same explicit loss is eventually bounded by every positive power. -/
lemma placeLoss_eventually_le_rpow (P : Parameters) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, P.placeLoss x ≤ x ^ δ := by
  unfold placeLoss
  exact eventually_exp_sqrt_le_rpow (by positivity) hδ

/-- The auxiliary scale is large enough for the original sparsity argument even with
a dimension varying in y. No prime window is requested at this scale. -/
lemma eventually_isLargeScale_subpower (P : Parameters) :
    ∀ᶠ y : ℝ in atTop, P.IsLargeScale ⌈y / √(y * log y)⌉₊ y
      (exp ((100 + 99 * (P.q₀ : ℝ) * P.d) * √(y * log y))) := by
  let K : ℝ := 100 + 99 * (P.q₀ : ℝ) * P.d
  have hK : 100 ≤ K := le_add_of_nonneg_right (by positivity)
  have hKpos : 0 < K := by linarith only [hK]
  filter_upwards [eventually_ge_atTop (2e6 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop (1e12 * P.constantBound),
    eventually_ge_atTop (2 * classNumber P.K + 2 : ℝ),
    eventually_mul_sqrt_le hKpos (show (0 : ℝ) < 1 / 1200 by norm_num)]
    with y hy hl hc hclass hsmall
  let z := √(y * log y)
  let n := ⌈y / z⌉₊
  change P.IsLargeScale n y (exp (K * z))
  change K * z ≤ 1 / 1200 * y at hsmall
  have hypos : 0 < y := by linarith only [hy]
  have hln : 0 ≤ log y := zero_le_one.trans hl
  have hly : log y ≤ y := log_le_self hypos.le
  have hzsq : z ^ 2 = y * log y := Real.sq_sqrt (mul_nonneg hypos.le hln)
  have hlz : log y ≤ z := Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hly hln)
  have hzy : z ≤ y := Real.sqrt_le_iff.2 ⟨hypos.le, by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hly hypos.le⟩
  have hz : 0 < z := by linarith only [hl, hlz]
  have hKz : 100 * z ≤ K * z := mul_le_mul_of_nonneg_right hK hz.le
  have hn : 0 < n := Nat.ceil_pos.2 (div_pos hypos hz)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnlow : y ≤ (n : ℝ) * z := (div_le_iff₀ hz).1 (Nat.le_ceil _)
  have hnup : (n : ℝ) * z ≤ 2 * y := by
    have hc' : (n : ℝ) ≤ y / z + 1 := (Nat.ceil_lt_add_one (div_pos hypos hz).le).le
    have ht : (n : ℝ) - 1 ≤ y / z := by linarith only [hc']
    linarith only [(le_div_iff₀ hz).1 ht, hzy]
  have hnlog : (n : ℝ) * log y ≤ 2 * z := by
    apply (mul_le_mul_iff_left₀ hz).1
    linarith only [mul_le_mul_of_nonneg_right hnup hln, hzsq]
  have hnle : (n : ℝ) ≤ 2 * z := (le_mul_of_one_le_right hnpos.le hl).trans hnlog
  have hlarge : 2e6 * y ≤ exp (K * z) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) hypos.ne']
    linarith only [log_le_log (by norm_num) hy, hlz, hKz, hz]
  refine
    { log_W_le := by rw [log_exp]; linarith only [hy, hsmall]
      const_le := by rw [log_exp]; linarith only [hc, hlz, hKz, hz]
      mul_y_le_W := hlarge
      classNumber_le := by linarith only [hclass, hlarge, hypos]
      n_pos := hn
      add_one_le := by linarith only [hnle, hzy, hlarge, hy]
      le_mul_log_W := ?_
      pow_le := ?_
      mul_two_pow_le := ?_ }
  · rw [log_exp]
    calc
      99 * (P.q₀ : ℝ) * P.d * y ≤ K * y :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hypos.le
      _ ≤ K * ((n : ℝ) * z) := mul_le_mul_of_nonneg_left hnlow hKpos.le
      _ = _ := by ring
  · rw [← log_le_iff_le_exp (by positivity), log_pow, log_mul (by norm_num) hypos.ne']
    have h5184 : log 5184 ≤ log y := log_le_log (by norm_num) (by linarith only [hy])
    linarith only [mul_le_mul_of_nonneg_left h5184 hnpos.le, hnlog, hKz, hz]
  · rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) hnpos.ne', log_mul (by norm_num) hypos.ne', log_pow]
    have h7776 : log 7776 ≤ log y := log_le_log (by norm_num) (by linarith only [hy])
    have h2 : log 2 ≤ 2 := log_le_self (by norm_num)
    linarith only [h7776, log_le_self hnpos.le, mul_le_mul_of_nonneg_left h2 hnpos.le,
      hnle, hlz, hKz, hz]

/-- The auxiliary scale and comparison with the scale of the prime windows. -/
lemma eventually_subpower_scale (P : Parameters) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∃ (n' : ℕ) (W' : ℝ), P.IsLargeScale n' (log x) W' ∧
      W' ≤ (x : ℝ) ^ (ε / 6) ∧ W' ^ 6 = P.placeLoss x := by
  let K : ℝ := 100 + 99 * (P.q₀ : ℝ) * P.d
  have hle := eventually_exp_sqrt_le_rpow (show 0 < K by unfold K; positivity)
    (show 0 < ε / 6 by positivity)
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    P.eventually_isLargeScale_subpower, tendsto_natCast_atTop_atTop.eventually hle] with x hx h
  refine ⟨_, _, hx, h, ?_⟩
  rw [← exp_nat_mul, Nat.cast_ofNat, ← mul_assoc]
  rfl

end Parameters

/-- All the original fields and minimality properties with an explicit subpower loss. -/
theorem eventually_exists_subpower_data_fields (P : Parameters) {ε : ℝ} (he : 0 < ε)
    (he' : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.natX = x ∧
      D.natX₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
      IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} D.m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} D.r ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) ∧
      (#D.aPlaces : ℝ) ≤ #D.bPlaces * P.placeLoss x := by
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale he he'
  have h_four : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h_scale, P.eventually_subpower_scale he,
    hW.eventually (exists_prime_modEq_one_log_mem _ (n + 7) h_four),
    eventually_exists_data_of_isAdmissibleData P he he'] with x hx haux h_window h_data
  obtain ⟨n', W', hx', h_le, h_loss⟩ := haux
  -- admissible data exist, and they are the fields of the data `D`
  obtain ⟨m, r, s, b, T, g, α, N, β, h_adm, h_card⟩ :=
    hx.exists_dense_admissible_data hx' h_le h_window
  obtain ⟨D, h_fields, h_logX₁, h_logB⟩ := h_data m r s b T g α N β h_adm
  obtain rfl : D.m = m := h_fields.m_eq
  obtain rfl : D.r = r := h_fields.r_eq
  obtain rfl : D.natB = b := h_fields.natB_eq
  obtain rfl : D.towerExp = s := h_fields.towerExp_eq
  obtain rfl : D.bPlaces = T := eq_of_heq h_fields.bPlaces_heq
  have h_natB : IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB := by
    simpa only [h_fields.natX₁_eq, rpow_div_six_pow_six] using h_adm.isLeast_b
  have ha : #D.aPlaces = towerDeg D.towerExp :=
    Parameters.card_placeClass_eq_one_eq_towerDeg (P.q₀.dvd_mul_right (towerDeg D.towerExp))
  refine ⟨D, h_fields.natX_eq, h_fields.natX₁_eq, h_natB, h_adm.isLeast_m, h_adm.isLeast_r,
    h_logX₁, h_logB, ?_⟩
  simpa only [ha, h_loss] using h_card

/-- The two sets of places differ in size by at most the explicit subpower loss. -/
theorem eventually_exists_subpower_data (P : Parameters) {ε : ℝ} (he : 0 < ε)
    (he' : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.natX = x ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) ∧
      (#D.aPlaces : ℝ) ≤ #D.bPlaces * P.placeLoss x := by
  filter_upwards [eventually_exists_subpower_data_fields P he he'] with x hx
  obtain ⟨D, hX, -, -, -, -, hX₁, hB, h_card⟩ := hx
  exact ⟨D, hX, hX₁, hB, h_card⟩


#print axioms Parameters.placeLoss_pos
#print axioms Parameters.placeLoss_eventually_le_rpow
#print axioms Parameters.eventually_isLargeScale_subpower
#print axioms Parameters.eventually_subpower_scale
#print axioms eventually_exists_subpower_data_fields
#print axioms eventually_exists_subpower_data

end New

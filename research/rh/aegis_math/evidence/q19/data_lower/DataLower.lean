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

import New.UpperBound.Size.ArchimedeanSize

/-! Local test, not upstream. The lowered window `logLevelTarget - δ ≤ log N ≤ logLevelTarget + √logB`
through every place in the Split base that reads the `Data.log_N_mem` field (via
`log_N_mem_Icc_logLevelTarget`): `log_N_mem_Icc` and its instances, `mul_jetSize_sub_mainPrimeSum_sub_le`
(ArchimedeanSize.lean:111) and the second moment (FillingAdmissible.lean:652). The closure check at
the end confirms that none of the lowered lemmas reaches the stock window. -/

noncomputable section
namespace New.Data
open NumberField Set Nat WeilData Parameters Real
variable {P : Parameters} (D : Data P)

/-- Sharper lower end: `(m - 1) 19 log b - 15/2 log b ≤ log N₋`. -/
lemma logLevelTarget_ge_sharp :
    (D.m - 1) * (19 * D.logB) - 15 / 2 * D.logB ≤ D.logLevelTarget := by
  have h_one_le_weight (τ : D.Φ) : (1 : ℝ) ≤ D.weight τ := D.le_of_hasLogBound
  have h_two_le_m : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
  have hm_real : (2 : ℝ) ≤ D.m := mod_cast h_two_le_m
  have hL : (7 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hM : (D.M : ℝ) ∈ Icc (exp D.logB ^ 20) (exp D.logB ^ 22) := D.M_mem_Icc
  have h_conductor_le : (P.q₁ D.towerExp * P.d : ℕ) ≤ exp D.logB := D.le_of_hasLogBound
  have h_rootDiscr : rootDiscr (P.E D.towerExp) ∈ Icc (1 : ℝ) (P.q₁ D.towerExp * P.d : ℕ) :=
    rootDiscr_mem_Icc (mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero) P.conductor_mem_differentIdeal
  obtain ⟨h_mean_lower, -⟩ :
      (∑ τ : P.Φ D.towerExp, log (D.weight τ : ℝ)) / Fintype.card (P.Φ D.towerExp) ∈
        Icc 0 D.logB :=
    sum_log_div_card_mem_Icc fun τ ↦ ⟨h_one_le_weight τ, D.weight_le_b τ⟩
  obtain ⟨h_scaled_lower, -⟩ :
      log (D.M * rootDiscr (P.E D.towerExp) / (2 * π)) ∈ Icc (19 * D.logB) (23 * D.logB) :=
    log_mul_div_two_pi_mem_Icc hL hM (Icc_subset_Icc_right h_conductor_le h_rootDiscr)
  rw [logLevelTarget_eq_logLevelMin]
  change _ ≤ D.m * ((∑ τ : P.Φ D.towerExp, log (D.weight τ : ℝ)) / Fintype.card (P.Φ D.towerExp)) +
    (D.m - 1) * log (D.M * rootDiscr (P.E D.towerExp) / (2 * π)) - 15 / 2 * D.logB
  have hm_sub : (0 : ℝ) ≤ D.m - 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h_scaled_lower hm_sub,
    mul_nonneg (by linarith : (0 : ℝ) ≤ D.m) h_mean_lower]

/-- Same conclusion as `log_N_mem_Icc`, from the lowered window. -/
lemma log_N_mem_Icc_of_lower {δ : ℝ} (hδ' : δ ≤ 9 * D.logB / 8)
    (hlo : D.logLevelTarget - δ ≤ Real.log D.N) (hhi : Real.log D.N ≤ D.logLevelTarget + √D.logB) :
    Real.log D.N ∈ Icc (D.m * D.logB) (30 * D.m * D.logB) := by
  have h_sqrt : √D.logB ≤ 6 * D.m * D.logB := D.le_of_hasLogBound
  have hL : (7 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hm : (10000 : ℝ) ≤ D.m := mod_cast D.ten_thousand_le_m
  have h_sharp := D.logLevelTarget_ge_sharp
  obtain ⟨-, h_min_le⟩ := D.logLevelTarget_mem_Icc
  constructor <;> nlinarith

/-- Same instance as LevelAndTwists.lean:242, from the lowered window. -/
lemma hasLogBound_log_N_of_lower {δ : ℝ} (hδ' : δ ≤ 9 * D.logB / 8)
    (hlo : D.logLevelTarget - δ ≤ Real.log D.N) (hhi : Real.log D.N ≤ D.logLevelTarget + √D.logB)
    {u : Bool} :
    D.HasLogBound u (Real.log D.N) (D.logX / 2 + Real.log D.logB + (if u then 32 else 0)) :=
  .of_mem_Icc (D.m * D.logB) (30 * D.m * D.logB) (D.log_N_mem_Icc_of_lower hδ' hlo hhi)
    (by cases u <;> grind [D.scale_inequalities])

end New.Data
end

namespace New.Data
open Finset Real Filling Subgroup MulAction Fintype Shape NeZero NumberField
variable {P : Parameters} (D : Data P)

theorem mainSecondMoment_ratio_of_lower {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : D.logLevelTarget - δ ≤ log D.N) (hhi : log D.N ≤ D.logLevelTarget + √D.logB) :
    -(D.f * D.k * D.logB / 4) - 2 * (D.f * D.k * δ) ≤
        log (D.filling.mainSecondMoment / D.filling.identitySecondMoment) -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f)) ∧
      log (D.filling.mainSecondMoment / D.filling.identitySecondMoment) -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f)) ≤
      D.f * D.k * D.logB / 4 := by
  -- Insert the sizes of the degree, of the ratio of the masses and of `N` into the formula for the
  -- ratio. All factorials cancel except `(k - 1)!`.
  have k_le_r : D.k ≤ D.r := D.k_le_r
  have k_pos : 0 < D.k := D.k_pos
  have two_le_N : 2 ≤ D.N := D.N_prime.two_le
  have pred_pos : (0 : ℝ) < D.N ^ D.k - 1 := D.pow_sub_one_pos
  have M_pos : 0 < D.M := pos D.M
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have rd_pos : 0 < rootDiscr D.E := rootDiscr_pos D.E
  have dim_pos : 0 < Fintype.card D.filling.BesselCoord := card_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have mass_r_pos : 0 < mass D.E D.r := mass_pos D.E D.r
  have h_order : (D.filling.unipotentOrder : ℝ) =
      D.M ^ (D.f * (D.ϱ * (2 * D.k + 2 * D.ϱ + 1))) := by
    rw [unipotentOrder, Shape.k, card_X₀, Nat.cast_pow]
    rfl
  -- The range of `N`, and `N ^ k - 1` against `N ^ k`.
  have log_N : (D.f * D.k) • log D.N ∈
      Set.Icc ((D.f * D.k) • (D.logLevelTarget - δ)) ((D.f * D.k) • (D.logLevelTarget + √D.logB)) :=
    (nsmul_right_mono _).mapsTo_Icc ⟨hlo, hhi⟩
  have log_pred_le : D.f • log (D.N ^ D.k - 1) ≤ D.f • log (D.N ^ D.k) :=
    nsmul_le_nsmul_right (log_le_log pred_pos (sub_one_lt _).le) _
  have log_ratio : D.f • log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ D.f • (2 / D.N : ℝ) :=
    nsmul_le_nsmul_right D.log_pow_div_pow_sub_one_le _
  have mul_mean_log_weight_eq :
      D.k * D.m * (D.f * ((∑ v : D.Φ, log (D.weight v)) / D.f)) =
      D.k * D.m * ∑ v : D.Φ, log (D.weight v) := by rw [mul_div_cancel₀ _ (ne _)]
  -- The degree and the ratio of the masses, with their factorials.
  have log_deg : log D.filling.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r, log l.factorial ∈
      Set.Icc (∑ v : D.Φ, D.m * ((D.k - 1) * log (D.weight v)))
        (∑ v : D.Φ, D.m * (D.r * (log (D.weight v) + D.x⁻¹))) :=
    D.log_filling_besselDegree_mem_Icc
  have mass_ratio : |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
        log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := D.abs_sum_log_mass_ratio_sub_le
  have first_factorial : D.f * ∑ i ∈ Ico (D.k - 1) D.k, log i.factorial =
      D.f * ∑ i ∈ {D.k - 1}, log i.factorial := by rw [D.k.Ico_pred_singleton k_pos]
  -- The remaining terms are small against `f k log b`.
  have rest_small :
      |D.f * (D.m - 1) * (D.ϱ * log (D.M * D.rootDisc / 2 / π) + log (√D.rootDisc / 2 / π)) -
      D.m * ∑ v : D.Φ, log (D.weight v)| ≤ D.f * D.k * D.logB / 4 - (log (1 + D.b⁻¹ ^ 9) +
        D.m * (D.m * ∑ v : D.Φ, log (D.weight v) + D.f * D.r * D.x⁻¹) + D.f * D.k * √D.logB) :=
    le_sub_iff_add_le.mpr D.le_of_hasLogBound
  rw [mainSecondMoment_div_identitySecondMoment_eq, h_order]
  simp only [eq_tsub_of_add_eq D.r_add_one] at *
  -- Expand the logarithms and the sums: `sum_range_sub` telescopes the mass terms, and
  -- `sum_range_id` evaluates the sums of the indices. What is left is linear in the logarithms, in
  -- the sums of `log i!` and in `log b`.
  simp (disch := intros; first | positivity | omega) only [log_div, log_mul, log_pow, log_sqrt,
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_id, ← Nat.choose_two_right,
    card_univ, logLevelTarget, abs_le, ↓sum_Ico_eq_sub, Set.mem_Icc, sum_sub_distrib, ← mul_sum,
    sum_singleton, ← sum_mul, ← Nat.cast_sum _ (·), ↓sum_range_sub (log <| mass D.E ·)] at *
  push_cast (disch := apply D.nat_le_of_hasLogBound) [Nat.cast_choose_two, ← add_assoc,
    m_eq_two_mul_varrho_add_two] at *
  have hfk : (0:ℝ) ≤ D.f * D.k * δ := by positivity
  constructor <;> linarith

end New.Data

noncomputable section
namespace New.Data
open Finset Real Parameters Stirling
variable {P : Parameters} (D : Data P)

/-- Same instance as LevelAndTwists.lean:250 (`b¹⁰¹ ≤ N`), from the lowered window. -/
lemma hasLogLower_N_of_lower {δ : ℝ} (hδ' : δ ≤ 9 * D.logB / 8)
    (hlo : D.logLevelTarget - δ ≤ Real.log D.N) (hhi : Real.log D.N ≤ D.logLevelTarget + √D.logB) :
    D.HasLogLower D.N (101 * D.logB) := by
  have hL : (7 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hm : (10000 : ℝ) ≤ D.m := mod_cast D.ten_thousand_le_m
  have h_mL := (D.log_N_mem_Icc_of_lower hδ' hlo hhi).1
  have h_log : 101 * D.logB ≤ Real.log D.N := by nlinarith
  have hN : (0 : ℝ) < D.N := Nat.cast_pos.2 D.N_prime.pos
  exact D.hasLogLower_iff.2 ((Real.le_log_iff_exp_le hN).1 h_log)

/-- The proposition `5 ≤ N` used inside `Data.filling` (as `filling._proof_87`), from the lowered
window. -/
lemma five_le_N_of_lower {δ : ℝ} (hδ' : δ ≤ 9 * D.logB / 8)
    (hlo : D.logLevelTarget - δ ≤ Real.log D.N) (hhi : Real.log D.N ≤ D.logLevelTarget + √D.logB) :
    (5 : ℝ) ≤ D.N := by
  have hL : (7 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hm : (10000 : ℝ) ≤ D.m := mod_cast D.ten_thousand_le_m
  have h_mL := (D.log_N_mem_Icc_of_lower hδ' hlo hhi).1
  have hN : (0 : ℝ) < D.N := Nat.cast_pos.2 D.N_prime.pos
  have h5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have : Real.log 5 ≤ Real.log D.N := by nlinarith
  exact (Real.log_le_log_iff (by norm_num) hN).1 this

/-- Same conclusion as `mul_jetSize_sub_mainPrimeSum_sub_le` (ArchimedeanSize.lean:105), from the
lowered window with `0 ≤ δ ≤ log b / 2`. The stock proof uses `15/2 ≤ 8`; the lowering uses the
remaining `1/2`. -/
lemma mul_jetSize_sub_mainPrimeSum_sub_le_of_lower {δ : ℝ} (hδ' : δ ≤ D.logB / 2)
    (hlo : D.logLevelTarget - δ ≤ log D.N) :
    D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N ≤ 32 * (D.a * D.logB) := by
  set w : ℝ := (∑ τ : D.Φ, log (D.weight τ)) / D.f
  set G : ℝ := log (D.M * D.rootDisc / (2 * Real.pi))
  have level : D.m * (w + G) - (G + 15 / 2 * D.logB) - δ ≤ log D.N := by
    grw [← hlo, logLevelTarget]
    linarith
  have h_stirling : D.m * (1 + log D.a / 2) ≤ D.a * D.logB := D.le_of_hasLogBound
  have h_size : G ≤ 23 * D.logB := le_of_abs_le D.abs_log_M_mul_rootDisc_le
  calc D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N
      ≤ D.m * (D.a * (w + G) + (1 + log D.a / 2)) -
          D.a * (D.m * (w + G) - (G + 15 / 2 * D.logB) - δ) := by
        grw [D.jetSize_sub_mainPrimeSum_le, ← level]
    _ = D.m * (1 + log D.a / 2) + D.a * (G + 15 / 2 * D.logB + δ) := by ring
    _ ≤ D.a * D.logB + D.a * (23 * D.logB + 15 / 2 * D.logB + D.logB / 2) := by
        grw [h_stirling, h_size, hδ']
    _ = 32 * (D.a * D.logB) := by ring

/-- The stock statement is the case `δ = 0`. -/
example : D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N ≤ 32 * (D.a * D.logB) :=
  D.mul_jetSize_sub_mainPrimeSum_sub_le_of_lower (δ := 0)
    (by have h : (0 : ℝ) < D.logB := HasLogBound.pos D; linarith)
    (by simpa using D.log_N_mem_Icc_logLevelTarget.1)

end New.Data
end

namespace WindowCheck
open Lean Elab Command

def isLocal (n : Name) : Bool := (`New).isPrefixOf n || (`AegisOmega).isPrefixOf n

/-- Local constants reachable from `root` through types and bodies, with the constant that first
reached each one. -/
partial def closure (env : Environment) (root : Name) (cut : List Name := []) :
    Std.HashMap Name Name := Id.run do
  let mut seen : Std.HashMap Name Name := ({} : Std.HashMap Name Name).insert root root
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!; stack := stack.pop
    if cut.contains n then continue
    match env.find? n with
    | none => pure ()
    | some ci =>
      let cs := ci.type.getUsedConstants ++ (match ci with
        | .thmInfo v => v.value.getUsedConstants | .defnInfo v => v.value.getUsedConstants
        | .opaqueInfo v => v.value.getUsedConstants | _ => #[])
      for c in cs do
        if isLocal c && !seen.contains c then
          seen := seen.insert c n; stack := stack.push c
  return seen

def stockWindow : List Name :=
  [`New.Data.log_N_mem, `New.Data.log_N_mem_Icc_logLevelTarget, `New.Data.log_N_mem_Icc,
   `New.Data.instHasLogBoundLogCastRealNHAddHDivLogXOfNatLogBIteEqBoolTrue]

def runCheck (cut : List Name) (ids : Array Ident) : CommandElabM Unit := do
  let env ← getEnv
  for id in ids do
    let root := id.getId
    unless env.contains root do throwError "unknown {root}"
    let m := closure env root cut
    let mut hits : Array String := #[]
    for (c, p) in m.toList do
      let s := c.toString
      if stockWindow.contains c || s.endsWith ".log_N_mem" ||
          (s.startsWith "New.Data.inst" && (s.splitOn "LogCastRealN").length > 1) then
        let mut chain : List Name := [c]
        let mut cur := p
        for _ in [0:40] do
          chain := cur :: chain
          if cur == root then break
          cur := m.getD cur root
        hits := hits.push s!"{chain}"
    logInfo m!"{root} (cut {cut}): closure {m.size} local constants; stock-window hits: {hits.size} {hits.toList}"

elab "#window_check " ids:ident* : command => runCheck [] ids

/-- Same, but the instance `b¹⁰¹ ≤ N` (LevelAndTwists.lean:250) is not expanded. -/
elab "#window_check_cut101 " ids:ident* : command =>
  runCheck [`New.Data.instHasLogLowerCastRealNHMulOfNatLogB] ids

end WindowCheck

#window_check New.Data.logLevelTarget_ge_sharp New.Data.log_N_mem_Icc_of_lower
  New.Data.hasLogBound_log_N_of_lower New.Data.hasLogLower_N_of_lower
  New.Data.mainSecondMoment_ratio_of_lower New.Data.mul_jetSize_sub_mainPrimeSum_sub_le_of_lower
  New.Data.five_le_N_of_lower
#window_check New.Data.mul_jetSize_sub_mainPrimeSum_sub_le
  New.Data.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le

#window_check_cut101 New.Data.mainSecondMoment_ratio_of_lower

-- The proof term of `Data.filling` that reaches the stock window; its type is a proposition.
#check @New.Data.filling._proof_87

#print axioms New.Data.logLevelTarget_ge_sharp
#print axioms New.Data.log_N_mem_Icc_of_lower
#print axioms New.Data.hasLogBound_log_N_of_lower
#print axioms New.Data.hasLogLower_N_of_lower
#print axioms New.Data.mainSecondMoment_ratio_of_lower
#print axioms New.Data.mul_jetSize_sub_mainPrimeSum_sub_le_of_lower
#print axioms New.Data.five_le_N_of_lower

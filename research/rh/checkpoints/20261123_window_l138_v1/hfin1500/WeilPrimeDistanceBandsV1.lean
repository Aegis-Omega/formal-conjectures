import ExactFarPrime

open AEGIS.WeilMixedClosureV2
open AEGIS.RHCanonicalFineLocalizationV1
open AEGIS.RHCanonicalSeparatedArchV1
open AEGIS.RHCanonicalPrimeLedgerV1
open AEGIS.WeilMixedAlgebraV2
open AEGIS.WeilThreeBlockTranslatedPacketsV22
open AEGIS.WeilLogCoordinateIsometryV21
open ExactFarPrime

namespace AEGIS.WeilPrimeDistanceBandsV1

private theorem real_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast h)
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

/-- A retained prime power can contribute only near its logarithmic distance. -/
theorem prime_distance_bound {L : ℝ} {g : WeilCompactSmoothGV1}
    (d : FineLocalization L g) (b c : Fin (d.n / 64 + 1)) {n : ℕ}
    (hn : n ∈ supportedPrimeIndices d b c) :
    |(Nat.dist b.val c.val : ℝ) - 4 * Real.log (↑(n + 1 : ℕ) : ℝ)| ≤ 65 / 64 := by
  classical
  have hs := ((Finset.mem_filter.mp hn).2).2
  let x : ℝ := ((b.val : ℝ) - c.val) / 4
  let u : ℝ := Real.log (↑(n + 1 : ℕ) : ℝ)
  have hu : 0 ≤ u := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hs' : |x - u| ≤ 65 / 256 ∨ |x - (-u)| ≤ 65 / 256 := by
    rcases hs with h | h
    · left
      rcases h with ⟨hl, hr⟩
      dsimp [macroLeft, macroRight] at hl hr
      exact abs_le.mpr ⟨by dsimp [x, u]; linarith, by dsimp [x, u]; linarith⟩
    · right
      rcases h with ⟨hl, hr⟩
      dsimp [macroLeft, macroRight] at hl hr
      exact abs_le.mpr ⟨by dsimp [x, u]; linarith, by dsimp [x, u]; linarith⟩
  have bound (v : ℝ) (hv : |v| = u) (h : |x - v| ≤ 65 / 256) :
      |(|x|) - u| ≤ 65 / 256 := by
    have a := abs_sub_abs_le_abs_sub x v
    have b := abs_sub_abs_le_abs_sub v x
    rw [hv] at a b
    rw [abs_sub_comm v x] at b
    exact abs_le.mpr ⟨by linarith, a.trans h⟩
  have hb : |(|x|) - u| ≤ 65 / 256 := by
    rcases hs' with h | h
    · exact bound u (abs_of_nonneg hu) h
    · exact bound (-u) (by rw [abs_neg, abs_of_nonneg hu]) h
  rw [real_dist]
  change |(|(b.val : ℝ) - c.val|) - 4 * u| ≤ _
  have e : |(b.val : ℝ) - c.val| = 4 * |x| := by
    dsimp [x]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    ring
  rw [e, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  linarith

/-- At any cutoff and for any retained prime power, active integer distance
bands are contained in three consecutive bands. The parameter n is unbounded. -/
theorem prime_distance_bands {L : ℝ} {g : WeilCompactSmoothGV1}
    (d : FineLocalization L g) (b c b' c' : Fin (d.n / 64 + 1)) {n : ℕ}
    (h : n ∈ supportedPrimeIndices d b c) (h' : n ∈ supportedPrimeIndices d b' c') :
    Nat.dist (Nat.dist b.val c.val) (Nat.dist b'.val c'.val) ≤ 2 := by
  have h1 := abs_le.mp (prime_distance_bound d b c h)
  have h2 := abs_le.mp (prime_distance_bound d b' c' h')
  have hlt : (Nat.dist (Nat.dist b.val c.val) (Nat.dist b'.val c'.val) : ℝ) < 3 := by
    rw [real_dist]
    apply abs_lt.mpr
    constructor <;> linarith
  have hnat : Nat.dist (Nat.dist b.val c.val) (Nat.dist b'.val c'.val) < 3 := by
    exact_mod_cast hlt
  omega

/-- Two bands at least three apart share no retained prime power. -/
theorem prime_support_disjoint {L : ℝ} {g : WeilCompactSmoothGV1}
    (d : FineLocalization L g) (b c b' c' : Fin (d.n / 64 + 1))
    (hgap : 3 ≤ Nat.dist (Nat.dist b.val c.val) (Nat.dist b'.val c'.val)) :
    Disjoint (supportedPrimeIndices d b c) (supportedPrimeIndices d b' c') := by
  classical
  refine Finset.disjoint_left.mpr fun n h h' => ?_
  have hnear := prime_distance_bands d b c b' c' h h'
  omega

/-- A phase change preserves the support constraint but reverses the real
mixed prime contribution. Geometry alone cannot assign a pair sign. -/
theorem prime_real_neg_preserves_log_support (p q : WeilCompactSmoothGV1) (lo hi : ℝ)
    (hp : LogSupportIn p lo hi) :
    LogSupportIn (scalePacket (-1) p) lo hi ∧
      (primeMixed (scalePacket (-1) p) q).re = -(primeMixed p q).re := by
  constructor
  · unfold LogSupportIn at hp ⊢
    refine (closure_minimal ?_ (isClosed_tsupport _)).trans hp
    intro t ht
    by_contra ht'
    have hz := image_eq_zero_of_notMem_tsupport ht'
    apply ht
    have hscale : logLift (scalePacket (-1) p).1 t = (-1 : ℂ) * logLift p.1 t := by
      unfold logLift
      change (Real.exp (t / 2) : ℂ) * ((-1 : ℂ) * p.1 (Real.exp t)) = _
      ring
    rw [hscale, hz, mul_zero]
  · rw [primeMixed_scale_left]
    simp

end AEGIS.WeilPrimeDistanceBandsV1

#print axioms AEGIS.WeilPrimeDistanceBandsV1.prime_distance_bound
#print axioms AEGIS.WeilPrimeDistanceBandsV1.prime_distance_bands
#print axioms AEGIS.WeilPrimeDistanceBandsV1.prime_support_disjoint
#print axioms AEGIS.WeilPrimeDistanceBandsV1.prime_real_neg_preserves_log_support

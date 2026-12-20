import AegisSixthV1
import AegisScaleSixthV1
import New.Reduction.PrimeSums
import AegisPlaceChoiceV1
import AegisDenseScaleV1

/-!
# A seven-sixths bill on the actual signed remainder

We carry it all the way to primeRemainder without reverting to a higher-power
premise. Epsilon is held fixed before the data are selected.
The existence lemma and the finite prime identity are from Levent Alpöge,
readable edition by Anthropic. See the common AegisPriceV1 for the PNT
bound on the second scale.
-/

noncomputable section
namespace AegisOmega.Discrete.Lift
open Finset Module Filter New New.Data Real
set_option synthInstance.maxHeartbeats 200000

theorem sixth_places {P : Parameters} (D : Data P) :
    (D.m:ℝ) * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x -
        primeRemainder P.d P.q₀ (exp D.logX₁)) +
        #D.aPlaces * primeRemainder P.d 1 (exp D.logX₁)) ≤
    275 * ((#D.aPlaces : ℝ) * (P.q₀.totient:ℝ) * (D.logB * Real.exp (Real.log D.logB / 6))) := by
  have h := sixth_cost D
  have ha : (0:ℝ) < D.a := HasLogBound.pos D
  apply le_of_mul_le_mul_left _ ha
  rw [D.totalRemainder_eq,D.f_eq_card_aPlaces_mul,Nat.cast_mul] at h
  unfold x₁ at h
  exact (le_of_eq (by ring)).trans (h.trans (le_of_eq (by ring)))

theorem scaled_sixth {P : Parameters} (D : Data P)
    (hU : D.x * primeRemainder P.d P.q₀ (exp D.logX₁) ≤ 1)
    (hV : -(D.x * primeRemainder P.d 1 (exp D.logX₁)) ≤ 1) :
    D.x * primeRemainder P.d P.q₀ D.x ≤
      275 * (P.q₀.totient:ℝ) * (D.logB^2*Real.exp (Real.log D.logB / 6)) * √D.x + (1 + D.logB) := by
  have hm : √D.x ≤ D.m := sqrt_le_iff.mpr ⟨by positivity, D.m_sq_mem_Icc.1⟩
  have hL : 0 < D.logB := HasLogBound.pos D
  have hcard : (#D.aPlaces:ℝ) ≤ #D.bPlaces * D.logB :=
    D.card_aPlaces.symm ▸ D.towerDeg_le_card_bPlaces_mul
  have hA : (0:ℝ) < #D.aPlaces := by
    rw [D.card_aPlaces, towerDeg]
    positivity
  have hB : (0:ℝ) < #D.bPlaces := pos_of_mul_pos_left (hA.trans_le hcard) hL.le
  exact normalize_sixth (Real.exp (Real.log D.logB / 6)) hA.le hB (HasLogBound.pos D) hL.le (Real.exp_pos _).le (Nat.cast_nonneg _)
    hcard hm hU hV (sixth_places D)

/-- Here t is a separately witnessed bound for the ratio of place counts. -/
theorem scaled_dense {P : Parameters} (D : Data P) {t : ℝ} (ht : 0 ≤ t)
    (hcard : (#D.aPlaces:ℝ) ≤ #D.bPlaces * t)
    (hU : D.x * primeRemainder P.d P.q₀ (exp D.logX₁) ≤ 1)
    (hV : -(D.x * primeRemainder P.d 1 (exp D.logX₁)) ≤ 1) :
    D.x * primeRemainder P.d P.q₀ D.x ≤
      275 * (P.q₀.totient:ℝ) * (t*D.logB*Real.exp (Real.log D.logB / 6)) * √D.x + (1 + t) := by
  have hm : √D.x ≤ D.m := sqrt_le_iff.mpr ⟨by positivity, D.m_sq_mem_Icc.1⟩
  have hL : 0 < D.logB := HasLogBound.pos D
  have hA : (0:ℝ) < #D.aPlaces := by
    rw [D.card_aPlaces, towerDeg]
    positivity
  have hB : (0:ℝ) < #D.bPlaces := pos_of_mul_pos_left (hA.trans_le hcard) ht
  exact normalize_dense (Real.exp (Real.log D.logB / 6)) t hA.le hB (HasLogBound.pos D) hL.le (Real.exp_pos _).le ht (Nat.cast_nonneg _)
    hcard hm hU hV (sixth_places D)

theorem prime_bound_dense {d : ℕ} [hd : Fact d.Prime] (hmod : d % 18480 = 9239)
    {ε η β : ℝ} (he : 0 < ε) (he' : ε < 1/100) (hp : 0 < η) (hle : η ≤ ε)
    (hb : 1/2 + (7/6)*ε + η ≤ β) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * primeRemainder d 18480 (n:ℝ) ≤
       (1100 * ((18480:ℕ).totient:ℝ) + 2) * (n:ℝ)^β := by
  let P : Parameters := ⟨18480,d,dvd_rfl,hd.out,by omega⟩
  have sec := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (secondary (by omega : d ≠ 2) (residue_class hmod).2 he)
  filter_upwards [eventually_exists_dense_data P he he' hp hle, sec, eventually_ge_atTop (1:ℕ)]
    with n h hsec hn
  obtain ⟨D,hx,hy,hl,hcard⟩ := h
  have hxx : D.x = (n:ℝ) := D.exp_logX.trans (congrArg Nat.cast hx)
  obtain ⟨hU,hV⟩ := hsec _ hy
  have hh := scaled_dense D (t:=(n:ℝ)^η) (by positivity) hcard (hxx.symm ▸ hU) (hxx.symm ▸ hV)
  rw [hxx] at hh
  exact hh.trans (scale_dense (Nat.cast_nonneg _) (HasLogBound.pos D)
    (by exact_mod_cast hn) he hp hb hl.2)

#print axioms sixth_places
#print axioms scaled_sixth
#print axioms scaled_dense
#print axioms prime_bound_dense
end AegisOmega.Discrete.Lift
end

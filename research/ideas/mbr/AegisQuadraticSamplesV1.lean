import AegisQuadraticV1
import New.Reduction.PrimeSums
import New.Reduction.Data.Existence

/-!
# A square bill on the actual signed remainder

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

lemma normalize_square {A B m x L φ R U V : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hx : 0 < x)
    (hl : 0 ≤ L) (hp : 0 ≤ φ) (hr : A ≤ B*L) (hm : √x ≤ m)
    (hU : x*U ≤ 1) (hV : -(x*V) ≤ 1)
    (h : m * (B*(R-U) + A*V) ≤ 995*(A*φ*L^2)) :
    x*R ≤ 995*φ*L^3*√x + (1+L) := by
  have hm' := (sqrt_pos.mpr hx).trans_le hm
  have hk : x ≤ m*√x := by
    simpa [mul_self_sqrt hx.le] using mul_le_mul_of_nonneg_right hm (sqrt_nonneg x)
  have hcost : 995*(A*φ*L^2)*x ≤ 995*(B*L*φ*L^2)*(m*√x) := by
    gcongr
  apply le_of_mul_le_mul_left _ (mul_pos hm' hb)
  linarith only [mul_le_mul_of_nonneg_right h hx.le, hcost,
    mul_le_mul_of_nonneg_left hU (mul_pos hm' hb).le,
    mul_le_mul_of_nonneg_left hV (mul_nonneg hm'.le ha), mul_le_mul_of_nonneg_left hr hm'.le]

lemma scale_square {φ L x ε β : ℝ} (hp : 0 ≤ φ) (hl : 0 ≤ L) (hx : 1 ≤ x)
    (he : 0 < ε) (hb : 1/2 + 3*ε ≤ β) (h : L ≤ x^ε+1) :
    995*φ*L^3*√x + (1+L) ≤ (7960*φ+3) * x^β := by
  have hx' := zero_lt_one.trans_le hx
  have h₁ := one_le_rpow hx he.le
  have h₂ : L ≤ 2 * x^ε := by linarith
  have hu : 1+L ≤ 3 * x^β := by
    linarith [rpow_le_rpow_of_exponent_le hx (show ε ≤ β by linarith)]
  have hv : L^3*√x ≤ 8*x^β := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl h₂ 3) (sqrt_nonneg x)).trans ?_
    rw [mul_pow,← rpow_mul_natCast hx'.le, sqrt_eq_rpow,mul_assoc,← Real.rpow_add hx']
    rw [show (2:ℝ)^3 = 8 by norm_num]
    push_cast
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)
  linarith only [hu,mul_le_mul_of_nonneg_left hv hp]

theorem square_places {P : Parameters} (D : Data P) :
    (D.m:ℝ) * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x -
        primeRemainder P.d P.q₀ (exp D.logX₁)) +
        #D.aPlaces * primeRemainder P.d 1 (exp D.logX₁)) ≤
    995 * ((#D.aPlaces : ℝ) * (P.q₀.totient:ℝ) * D.logB ^ 2) := by
  have h := square_cost D
  have ha : (0:ℝ) < D.a := HasLogBound.pos D
  apply le_of_mul_le_mul_left _ ha
  rw [D.totalRemainder_eq,D.f_eq_card_aPlaces_mul,Nat.cast_mul] at h
  unfold x₁ at h
  exact (le_of_eq (by ring)).trans (h.trans (le_of_eq (by ring)))

theorem scaled_square {P : Parameters} (D : Data P)
    (hU : D.x * primeRemainder P.d P.q₀ (exp D.logX₁) ≤ 1)
    (hV : -(D.x * primeRemainder P.d 1 (exp D.logX₁)) ≤ 1) :
    D.x * primeRemainder P.d P.q₀ D.x ≤
      995 * (P.q₀.totient:ℝ) * D.logB ^ 3 * √D.x + (1 + D.logB) := by
  have hm : √D.x ≤ D.m := sqrt_le_iff.mpr ⟨by positivity, D.m_sq_mem_Icc.1⟩
  have hL : 0 < D.logB := HasLogBound.pos D
  have hcard : (#D.aPlaces:ℝ) ≤ #D.bPlaces * D.logB :=
    D.card_aPlaces.symm ▸ D.towerDeg_le_card_bPlaces_mul
  have hA : (0:ℝ) < #D.aPlaces := by
    rw [D.card_aPlaces, towerDeg]
    positivity
  have hB : (0:ℝ) < #D.bPlaces := pos_of_mul_pos_left (hA.trans_le hcard) hL.le
  exact normalize_square hA.le hB (HasLogBound.pos D) hL.le (Nat.cast_nonneg _)
    hcard hm hU hV (square_places D)

theorem prime_bound_square {d : ℕ} [hd : Fact d.Prime] (hmod : d % 18480 = 9239)
    {ε β : ℝ} (he : 0 < ε) (he' : ε < 1/100) (hb : 1/2 + 3*ε ≤ β) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * primeRemainder d 18480 (n:ℝ) ≤
       (7960 * ((18480:ℕ).totient:ℝ) + 3) * (n:ℝ)^β := by
  let P : Parameters := ⟨18480,d,dvd_rfl,hd.out,by omega⟩
  have sec := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (secondary (by omega : d ≠ 2) (residue_class hmod).2 he)
  filter_upwards [eventually_exists_data P he he', sec, eventually_ge_atTop (1:ℕ)]
    with n h hsec hn
  obtain ⟨D,hx,_,_,_,_,hy,hl⟩ := h
  have hxx : D.x = (n:ℝ) := D.exp_logX.trans (congrArg Nat.cast hx)
  obtain ⟨hU,hV⟩ := hsec _ hy
  have hh := scaled_square D (hxx.symm ▸ hU) (hxx.symm ▸ hV)
  rw [hxx] at hh
  exact hh.trans (scale_square (Nat.cast_nonneg _) (HasLogBound.pos D).le
    (by exact_mod_cast hn) he hb hl.2)

#print axioms square_places
#print axioms prime_bound_square
end AegisOmega.Discrete.Lift
end

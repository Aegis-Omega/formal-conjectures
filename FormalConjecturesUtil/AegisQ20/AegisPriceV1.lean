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

/-
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisMeshV1
public import FormalConjecturesUtil.AegisQ20.New.Reduction.Zeros.PrimeNumberTheorem

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Comparison retaining the full rank defect

The accounting below keeps the place counts until the last inequality.
For the auxiliary endpoint we use the unconditional prime number theorem in
`New.Reduction.Zeros.PrimeNumberTheorem` (Alpöge, Anthropic readable edition).
-/

/-! A sharpened finite comparison. Keep the unused directions at their
full price up to the final inequality. Algebra is separated here so
the geometry is checked with its actual, not rounded, dimensions. -/
namespace AegisOmega.Discrete.Lift
open Finset Filter
noncomputable section

open Real

theorem rank_price {n N m R A L δ : ℝ}
    (h : N*(A-3*L) ≤ n*(A-m*R+L) + 2*δ) :
    n * (m*R) + (N-n)*(A+L) ≤ N*(4*L) + 2*δ := by
  linarith only [h]

/-- No loss of a factor N/n. A rank defect increases the cost on
the left whenever the price of an unused direction exceeds the
threshold. The mechanism works for any n>0, conditional on the
input volume inequality for that n. -/
theorem absorb_defect {n N m R A L δ K : ℝ}
    (hn : 0 < n) (hN : n ≤ N) (hc : K ≤ A+L)
    (hi : N*(4*L)+2*δ ≤ N*K)
    (hv : N*(A-3*L) ≤ n*(A-m*R+L) + 2*δ) :
    m*R ≤ K := by
  apply le_of_mul_le_mul_left _ hn
  have h := (rank_price hv).trans hi
  linarith only [h,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hN)]

lemma two_logs (L : ℝ) (hL : 0 ≤ L) :
    log (1+2*exp L ^ 2) ≤ 2*L + log 3 := by
  have hb : 1 ≤ exp L := one_le_exp hL
  have he : 1 + 2*exp L ^ 2 ≤ 3 * exp L ^ 2 := by nlinarith
  refine (log_le_log (by positivity) he).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_pow,log_exp]
  push_cast
  exact le_of_eq (add_comm _ _)

def charge (U L : ℝ) := (44*L + 20*log 3)*U

theorem index_cost {N r U L : ℝ} (hN : 0 ≤ N) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hi : r ≤ 5*N*log (1+2*exp L ^ 2)) :
    N*(4*(U*L)) + 2*(r*(2*U)) ≤ N*charge U L := by
  have hx := hi.trans (mul_le_mul_of_nonneg_left (two_logs L hL) (by positivity))
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right hx hU]

lemma charge_le {U L : ℝ} (hU : 0 ≤ U) (hL : 40 ≤ L) : charge U L ≤ 45*(U*L) := by
  have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  rw [charge,mul_left_comm (45:ℝ),mul_comm _ U]
  exact mul_le_mul_of_nonneg_left (by linarith) hU

theorem fourth_law {n N r U m R A L : ℝ}
    (hn : 0 < n) (hN : n ≤ N) (hU : 0 ≤ U) (hL : 40 ≤ L)
    (hc : 44*(U*L) ≤ A)
    (hi : r ≤ 5*N*log (1+2*exp L ^ 2))
    (hv : N*(A-3*(U*L)) ≤ n*(A-m*R+U*L) + 2*(r*(2*U))) :
    n*(m*R) + (N-n)*(A+U*L) ≤ N*charge U L ∧
    m*R ≤ charge U L ∧ m*R ≤ 45*(U*L) := by
  have hj := index_cost (hn.le.trans hN) hU (by linarith) hi
  have hk := charge_le hU hL
  have hf := absorb_defect hn hN (by linarith only [hc,hk] : charge U L ≤ A+U*L) hj hv
  exact ⟨(rank_price hv).trans hj,hf,hf.trans hk⟩

#print axioms fourth_law

end
end AegisOmega.Discrete.Lift

/-! Keep both end-point errors signed until the end. A,B are the
actual cardinalities of the two archimedean place sets. U,V are
different prime remainders evaluated at the *same* second scale. -/
namespace AegisOmega.Discrete.Lift
open Finset Filter
noncomputable section

open Real

lemma normalize_places {A B m x L φ R U V : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (hx : 0 < x)
    (hl : 0 ≤ L) (hp : 0 ≤ φ) (hr : A ≤ B*L) (hm : √x ≤ m)
    (hU : x*U ≤ 1) (hV : -(x*V) ≤ 1)
    (h : m * (B*(R-U) + A*V) ≤ 45*(A*φ*L^4)) :
    x*R ≤ 45*φ*L^5*√x + (1+L) := by
  have hm' := (sqrt_pos.mpr hx).trans_le hm
  have hk : x ≤ m*√x := by
    simpa [mul_self_sqrt hx.le] using mul_le_mul_of_nonneg_right hm (sqrt_nonneg x)
  have hcost : 45*(A*φ*L^4)*x ≤ 45*(B*L*φ*L^4)*(m*√x) := by
    gcongr
  apply le_of_mul_le_mul_left _ (mul_pos hm' hb)
  linarith only [mul_le_mul_of_nonneg_right h hx.le, hcost,
    mul_le_mul_of_nonneg_left hU (mul_pos hm' hb).le,
    mul_le_mul_of_nonneg_left hV (mul_nonneg hm'.le ha), mul_le_mul_of_nonneg_left hr hm'.le]

lemma scale_cost {φ L x ε β : ℝ} (hp : 0 ≤ φ) (hl : 0 ≤ L) (hx : 1 ≤ x)
    (he : 0 < ε) (hb : 1/2 + 5*ε ≤ β) (h : L ≤ x^ε+1) :
    45*φ*L^5*√x + (1+L) ≤ (1440*φ+3) * x^β := by
  have hx' := zero_lt_one.trans_le hx
  have h₁ := one_le_rpow hx he.le
  have h₂ : L ≤ 2 * x^ε := by linarith
  have hu : 1+L ≤ 3 * x^β := by
    linarith [rpow_le_rpow_of_exponent_le hx (show ε ≤ β by linarith)]
  have hv : L^5*√x ≤ 32*x^β := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl h₂ 5) (sqrt_nonneg x)).trans ?_
    rw [mul_pow,← rpow_mul_natCast hx'.le, sqrt_eq_rpow,mul_assoc,← Real.rpow_add hx']
    rw [show (2:ℝ)^5 = 32 by norm_num]
    push_cast
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)
  linarith only [hu,mul_le_mul_of_nonneg_left hv hp]

lemma slope_growth {x ε β : ℝ} {K : ℕ} (hx : 1 ≤ x)
    (hk : 1 ≤ ε/12 * K) (hg : 2 ≤ x^(ε/12))
    (hb : x^(ε/6)-1 ≤ β) :
    x^(ε/12) ≤ β ∧ x ≤ β^K := by
  have hx' := zero_lt_one.trans_le hx
  have ha : x^(ε/6) = (x^(ε/12))^2 := by
    rw [← rpow_mul_natCast hx'.le]
    congr 1; push_cast; ring
  have hc : x^(ε/12) ≤ β := by rw [ha] at hb; nlinarith
  refine ⟨hc,le_trans ?_ (pow_le_pow_left₀ (by positivity) hc K)⟩
  rw [← rpow_mul_natCast hx'.le]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hk

#print axioms normalize_places
#print axioms scale_cost

end
end AegisOmega.Discrete.Lift

/-! On the second scale the ordinary, unconditional twisted prime number
theorem suffices. The exponent K is fixed after ε, before x and y.
No common implicit constant across auxiliary primes is needed. -/
namespace AegisOmega.Discrete.Lift
open Finset Filter
noncomputable section

open New Real

lemma stabilize {d q : ℕ} [Fact d.Prime] [NeZero q] {ε : ℝ}
    (hd : d ≠ 2) (hc : q.Coprime d) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x^(ε/6)-1 ≤ y →
      x * |primeRemainder d q (exp y)| ≤ 1 := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((1:ℝ)/(ε/12))
  have hk : 1 ≤ ε/12*K := (div_lt_iff₀' (by positivity)).mp hK |>.le
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (eventually_abs_primeRemainder_le hd hc K)
  have hm := tendsto_rpow_atTop (by positivity : 0 < ε/12)
  filter_upwards [eventually_ge_atTop (1:ℝ), hm.eventually (eventually_ge_atTop (2:ℝ)),
    (tendsto_exp_atTop.comp hm).eventually (eventually_ge_atTop Z)] with x hx htwo hz
  intro y hy
  obtain ⟨hu,hv⟩ := slope_growth hx hk htwo hy
  have hp := zero_lt_one.trans_le hx
  have hl : Z ≤ exp y := le_trans hz (exp_le_exp.mpr hu)
  have hs := hZ _ hl
  rw [log_exp] at hs
  exact (mul_le_mul_of_nonneg_left hs hp.le).trans (by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (hp.trans_le hv),one_mul]
    exact hv)

lemma secondary {d q : ℕ} [Fact d.Prime] [NeZero q] {ε : ℝ}
    (hd : d ≠ 2) (hc : q.Coprime d) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x^(ε/6)-1 ≤ y →
      x * primeRemainder d q (exp y) ≤ 1 ∧ -(x * primeRemainder d 1 (exp y)) ≤ 1 := by
  filter_upwards [stabilize hd hc he, stabilize hd (Nat.coprime_one_left _) he,
    eventually_ge_atTop (0:ℝ)] with x h₁ h₂ hx
  intro y hy
  refine ⟨(mul_le_mul_of_nonneg_left (le_abs_self _) hx).trans (h₁ y hy),?_⟩
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hx).trans (h₂ y hy)

#print axioms secondary

end
end AegisOmega.Discrete.Lift

/-! Arithmetic interface. Only one node in each fourth-power interval
is required. We do not constrain the sign at any other node. -/
namespace AegisOmega.Discrete.Lift
open Finset Filter
noncomputable section

open New Real

def Paid (d q : ℕ) [Fact d.Prime] [NeZero q] (ε x : ℝ) : Prop :=
  ∃ y A B m L : ℝ, x^(ε/6)-1 ≤ y ∧ 0 ≤ A ∧ 0 < B ∧ √x ≤ m ∧
    0 ≤ L ∧ L ≤ x^ε+1 ∧ A ≤ B*L ∧
    m * (B*(primeRemainder d q x - primeRemainder d q (exp y)) +
         A*primeRemainder d 1 (exp y)) ≤ 45*(A*(q.totient:ℝ)*L^4)

def SparsePrice : Prop :=
  ∀ (d : ℕ) [Fact d.Prime], d % 18480 = 9239 →
    ∀ ε : ℝ, 0 < ε → ε < 1/100 →
      ∀ᶠ r : ℕ in atTop, ∃ t : ℕ, r^4 ≤ t ∧ t ≤ (r+1)^4 ∧ Paid d 18480 ε ((t:ℝ)+1)

lemma lift_paid {d q : ℕ} [Fact d.Prime] [NeZero q] {ε β : ℝ}
    (hd : d ≠ 2) (hc : q.Coprime d) (he : 0 < ε) (hb : 1/2 + 5*ε ≤ β) :
    ∀ᶠ x : ℝ in atTop, Paid d q ε x →
      x*primeRemainder d q x ≤ (1440*(q.totient:ℝ)+3)*x^β := by
  filter_upwards [eventually_ge_atTop (1:ℝ),secondary hd hc he] with x hx hsec
  rintro ⟨y,A,B,m,L,hy,ha,hb',hm,hl,hu,hr,h⟩
  have hh := hsec y hy
  exact (normalize_places ha hb' (zero_lt_one.trans_le hx) hl (Nat.cast_nonneg _)
    hr hm hh.1 hh.2 h).trans (scale_cost (by positivity) hl hx he hb hu)

lemma samples_of_sparse (h : SparsePrice) : SampleInput := by
  intro d inst hd β hβ _
  let ε : ℝ := min ((β - 1/2)/5) (1/200)
  have he : 0 < ε := lt_min (by linarith) (by norm_num)
  have he' : ε < 1/100 := (min_le_right _ _).trans_lt (by norm_num)
  have hb : 1/2 + 5*ε ≤ β := by
    have h₁ : ε ≤ (β-1/2)/5 := min_le_left ..
    linarith
  have hb' : 0 ≤ β := by linarith
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (lift_paid (by omega : d ≠ 2)
    (residue_class hd).2 he hb)
  let K := 1440*((18480:ℕ).totient:ℝ)+3
  let C := |centre d 18480| + density 18480
  have hp : 0 ≤ K := by unfold K; positivity
  have hc : 0 ≤ C := add_nonneg (abs_nonneg _) (density_pos _).le
  refine ⟨K*2^β+C, by positivity, ?_⟩
  filter_upwards [h d hd ε he he',eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop Z)]
    with r hr h₁ h₂
  obtain ⟨t,ht,ht',paid⟩ := hr
  have hrt : r ≤ t := le_trans (Nat.le_self_pow (by decide : 4 ≠ 0) r) ht
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast h₁.trans hrt
  have hzt : Z ≤ (t:ℝ)+1 :=
    le_trans h₂ (by exact le_trans (Nat.cast_le.mpr hrt) (by linarith))
  have h3 : ((t:ℝ)+1)*primeRemainder d 18480 ((t:ℝ)+1) ≤ K*(↑t+1)^β :=
    hZ _ hzt paid
  have h4 : ((t:ℝ)+1)^β ≤ (2:ℝ)^β*(t:ℝ)^β := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith) hb'
  have h5 := mul_le_mul_of_nonneg_left (one_le_rpow ht1 hb') hc
  refine ⟨t,ht,ht',?_⟩
  have hnode := (node_interval d 18480 t).2
  unfold C at *
  linarith only [hnode,h3,h5,le_abs_self (centre d 18480),mul_le_mul_of_nonneg_left h4 hp]

theorem rh_of_sparse (h : SparsePrice) : _root_.RiemannHypothesis :=
  rh_of_samples (samples_of_sparse h)

#print axioms samples_of_sparse
#print axioms rh_of_sparse

end
end AegisOmega.Discrete.Lift

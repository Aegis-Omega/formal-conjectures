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

/- Q20. Uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
Modified by AEGIS on 2026-12-27. See the local attribution notices below. -/
module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Tactic
public import FormalConjecturesUtil.AegisQ20.AegisFibreV1

@[expose] public section

/-! # A dense shell with no short weighted chords, lifted to all upper binary digits. -/

/- AEGIS research extension. See the accompanying note for the upstream inputs.
-/

/-
Copyright 2026 Anthropic, PBC.
Licensed under the Apache License, Version 2.0.
Adapted from the proof of Parameters.exists_large_isSparse in
lsernau/grh-lean @ 72fead102f663d5c7a407964a13dc0cf9d977207
grh/src/New/Reduction/Data/Existence.lean (readable edition of Alpöge).
The small quotient, fibre count and reduction of the congruence are additions.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

section
/-!
# Second moment of the squared length on the exact Behrend box

All sums are unnormalised. The mixed terms vanish by summing over
one coordinate of the actual box, with its actual uniform mean.
-/
noncomputable section
namespace AegisOmega.Band
open Finset Real Behrend

def radiusSq {n : ℕ} (v : Fin n → ℕ) := ∑ i, v i ^ 2
def mean (H : ℕ) : ℝ := (∑ a ∈ range H, (a:ℝ)^2) / H

lemma box_succ {n H : ℕ} (f : (Fin (n+1) → ℕ) → ℝ) :
    ∑ v ∈ box (n+1) H, f v =
    ∑ w ∈ box n H, ∑ a ∈ range H, f (Fin.cons a w) := by
  rw [← sum_product']
  refine sum_bij' (fun v _ ↦ ((fun i : Fin n ↦ v i.succ),v 0))
    (fun p _ ↦ Fin.cons p.2 p.1) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact mem_product.mpr ⟨mem_box.mpr fun i ↦ mem_box.mp hv i.succ,
      mem_range.mpr (mem_box.mp hv 0)⟩
  · intro p hp
    obtain ⟨hw,ha⟩ := mem_product.mp hp
    apply mem_box.mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa using mem_range.mp ha
    | succ i => simpa using mem_box.mp hw i
  · intro v _
    funext i
    cases i using Fin.cases <;> simp
  · intro p _
    ext i <;> simp
  · intro v _
    congr 1
    funext i
    cases i using Fin.cases <;> simp

lemma digit {H : ℕ} (hH : 0 < H) :
    (∑ a ∈ range H, ((a:ℝ)^2 - mean H)) = 0 ∧
    (∑ a ∈ range H, ((a:ℝ)^2 - mean H)^2) ≤ (H:ℝ)*(H:ℝ)^4/4 := by
  have hm : ∑ a ∈ range H, (a:ℝ)^2 = (H:ℝ) * mean H := by
    unfold mean
    rw [mul_div_cancel₀ _ (by positivity : (H:ℝ) ≠ 0)]
  constructor
  · rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hm, sub_self]
  have ha : ∑ a ∈ range H, ((a:ℝ)^2 - mean H)^2 ≤
      ∑ a ∈ range H, (((H:ℝ)^2 - 2*mean H) * (a:ℝ)^2 + (mean H)^2) := by
    apply sum_le_sum
    intro a ha
    have hlo : (a:ℝ) ≤ H := by exact_mod_cast (mem_range.mp ha).le
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hlo 2) (sq_nonneg (a:ℝ))]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, hm] at ha
  linarith only [ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (sq_nonneg ((H:ℝ)^2 - 2*mean H))]

theorem variance (n : ℕ) {H : ℕ} (hH : 0 < H) :
    (∑ v ∈ box n H, ((radiusSq v:ℝ) - n * mean H)^2) ≤
      (H:ℝ)^n * n * H^4/4 := by
  induction n with
  | zero =>
    simp_rw [radiusSq, Fin.sum_univ_zero]
    simp
  | succ n ih =>
    rw [box_succ]
    have slice (w : Fin n → ℕ) :
        (∑ a ∈ range H, ((radiusSq (Fin.cons a w):ℝ) - ↑(n+1) * mean H)^2) ≤
        (H:ℝ) * H^4/4 + H * ((radiusSq w:ℝ) - n*mean H)^2 := by
      let c := (radiusSq w:ℝ) - n*mean H
      calc
        _ = ∑ a ∈ range H, (((a:ℝ)^2-mean H)^2 + 2*c*((a:ℝ)^2-mean H) + c^2) := by
          apply sum_congr rfl
          intro a _
          unfold c radiusSq
          simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
          push_cast
          ring
        _ ≤ _ := by
          rw [sum_add_distrib,sum_add_distrib,← mul_sum,(digit hH).1,mul_zero,add_zero,
            sum_const, card_range, nsmul_eq_mul]
          exact add_le_add_left (digit hH).2 _
    apply le_trans (sum_le_sum (fun w _ ↦ slice w))
    rw [sum_add_distrib,sum_const,card_box,nsmul_eq_mul,← mul_sum]
    push_cast
    rw [pow_succ (H:ℝ) n]
    linarith only [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg H)]

end AegisOmega.Band
end
end

section
/-!
# Replace the total range of squared lengths by a concentration interval

This is the elementary second-moment refinement of the Behrend construction,
not a claim to priority for a result on sets free of progressions.
-/
noncomputable section
namespace AegisOmega.Band
open Finset Real Behrend

lemma window (c r : ℝ) (hr : 1 ≤ r) :
    ∃ J : Finset ℕ, (J.card:ℝ) ≤ 3*r ∧
      ∀ k : ℕ, |(k:ℝ)-c| ≤ r → k ∈ J := by
  let a := ⌈c-r⌉₊
  let J := Icc a ⌊c+r⌋₊
  refine ⟨J,?_,?_⟩
  · by_cases h : a ≤ ⌊c+r⌋₊
    · have h₁ := Nat.le_ceil (c-r)
      change c-r ≤ (a:ℝ) at h₁
      by_cases h₂ : 0 ≤ c+r
      · unfold J
        rw [Nat.card_Icc, Nat.cast_sub (by omega)]
        push_cast
        linarith only [h₁,hr,Nat.floor_le h₂]
      · have hh : ⌊c+r⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
        unfold J
        rw [Nat.card_Icc,hh,Nat.cast_sub (by omega)]
        push_cast
        linarith only [hr,Nat.cast_nonneg (α:=ℝ) a]
    · have he : J = ∅ := Icc_eq_empty_of_lt (by omega)
      rw [he,card_empty,Nat.cast_zero]
      linarith only [hr]
  intro k hk
  rw [abs_le] at hk
  exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith only [hk]),
    Nat.le_floor (by linarith only [hk])⟩

theorem dense_sphere {n H : ℕ} (hn : 0 < n) (hH : 0 < H) :
    ∃ k, (H:ℝ)^n / (4 * √(n:ℝ) * H^2) ≤ #(sphere n H k) := by
  let r := √(n:ℝ) * H^2
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le
    (one_le_sqrt.mpr (by exact_mod_cast hn)) (one_le_pow₀ (by exact_mod_cast hH))
  have hr' := zero_lt_one.trans_le hr
  let c := (n:ℝ)*mean H
  obtain ⟨J,hJ,hmap⟩ := window c r hr
  let S := box n H
  let G := S.filter (fun v ↦ |(radiusSq v:ℝ) - c| ≤ r)
  have hg : (S.card:ℝ)*r^2 ≤
      (G.card:ℝ)*r^2 + ∑ v ∈ S, ((radiusSq v:ℝ)-c)^2 := by
    calc
      _ = ∑ _v ∈ S, r^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ v ∈ S, ((if |(radiusSq v:ℝ)-c| ≤ r then r^2 else 0) +
          ((radiusSq v:ℝ)-c)^2) := by
        apply sum_le_sum
        intro v _
        split_ifs with hx
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · rw [zero_add]
          have ha := pow_le_pow_left₀ hr'.le (le_of_not_ge hx) 2
          rwa [sq_abs] at ha
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  have hv : (∑ v ∈ S, ((radiusSq v:ℝ)-c)^2) ≤ (H:ℝ)^n * r^2/4 := by
    unfold r
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _), ← pow_mul]
    refine le_trans (variance n hH) ?_
    exact le_of_eq (by ring)
  have hcard : 3 * (H:ℝ)^n ≤ 4*G.card := by
    have hc : (S.card:ℝ) = (H:ℝ)^n := by simp [S]
    rw [hc] at hg
    apply le_of_mul_le_mul_right _ (pow_pos hr' 2)
    linarith only [hg,hv]
  have hm : ∀ a ∈ G, radiusSq a ∈ J := fun a ha ↦ hmap _ (mem_filter.mp ha).2
  have hj : J.Nonempty := by
    have hh : 0 < (G.card:ℝ) := by linarith only [hcard, pow_pos (show 0 < (H:ℝ) by positivity) n]
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < G.card by exact_mod_cast hh)
    exact ⟨_,hm w hw⟩
  have hb : J.card • ((H:ℝ)^n / (4 * √(n:ℝ) * H^2)) ≤ (G.card:ℝ) := by
    rw [nsmul_eq_mul, mul_div_assoc', mul_assoc 4, div_le_iff₀ (by positivity)]
    change (J.card:ℝ)*(H:ℝ)^n ≤ (G.card:ℝ) * (4*r)
    linarith only [mul_le_mul_of_nonneg_right hJ (show 0 ≤ (H:ℝ)^n by positivity),
      mul_le_mul_of_nonneg_right hcard hr'.le]
  obtain ⟨k,_,hk⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm hj hb
  refine ⟨k, hk.trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro v hv'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hv'
  exact mem_filter.mpr ⟨(mem_filter.mp h₁).1,h₂⟩

end AegisOmega.Band
end
end

section
/-!
# Short directions in an integer box

The moment estimate in AegisBandMomentV1 remains unchanged. We will remove the
possible centres of short chords before projecting a band of squared radii.
-/
noncomputable section
namespace AegisOmega.Annular
open Finset Real Behrend Band

private lemma geometric {T : ℕ} (hT : 0 < T) (H : ℕ) :
    ∑ i ∈ range H, exp (-(i:ℝ)/T) ≤ (T:ℝ)+1 := by
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hs : ∀ m : ℕ, (∑ i ∈ range m, exp (-(i:ℝ)/T)) +
      ((T:ℝ)+1) * exp (-(m:ℝ)/T) ≤ (T:ℝ)+1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, Nat.cast_succ]
      have hb : (T:ℝ)+1 ≤ T * exp (1/(T:ℝ)) := by
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/(T:ℝ))) ht.le
        rw [mul_add, mul_one, mul_one_div_cancel ht.ne'] at this
        linarith only [this]
      have hc := mul_le_mul_of_nonneg_right hb (exp_pos (-((m:ℝ)+1)/T)).le
      rw [mul_assoc, ← Real.exp_add, show (1:ℝ)/T + -((m:ℝ)+1)/T = -(m:ℝ)/T by ring] at hc
      linarith only [hc,ih]
  exact (le_add_of_nonneg_right (by positivity)).trans (hs H)

private lemma mass {T : ℕ} (hT : 0 < T) (H n : ℕ) :
    ∑ v ∈ box n H, exp (-((∑ i, v i : ℕ) : ℝ)/T) ≤ ((T:ℝ)+1)^n := by
  induction n with
  | zero =>
    simp_rw [Fin.sum_univ_zero]
    simp [Behrend.card_box]
  | succ n ih =>
    rw [box_succ, pow_succ]
    calc
      _ ≤ ∑ v ∈ box n H, exp (-((∑ i, v i : ℕ) : ℝ)/T) * ((T:ℝ)+1) := by
        apply sum_le_sum
        intro v hv
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric hT H) (by positivity))
        rw [Finset.mul_sum]
        exact le_of_eq (sum_congr rfl fun a _ ↦ by
          rw [Fin.sum_univ_succ];simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_add]
          rw [← Real.exp_add];congr 1;ring)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right ih (by positivity)

def short (n H T : ℕ) :=
  (box n H).filter fun v ↦ ∑ i, v i ≤ n*T

theorem short_card (n H : ℕ) {T : ℕ} (hT : 2 ≤ T) :
    #(short n H T) ≤ (3*(T+1))^n := by
  have ht : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have he : exp (n:ℝ) ≤ (3:ℝ)^n := by
    rw [show exp (n:ℝ) = exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one]]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have hc : (#(short n H T) : ℝ) ≤ (3*((T:ℝ)+1))^n := calc
    _ = ∑ v ∈ short n H T, (1:ℝ) := by simp
    _ ≤ ∑ v ∈ short n H T, exp (n:ℝ) * exp (-((∑ i, v i : ℕ) : ℝ)/T) := by
      refine sum_le_sum fun v hv ↦ ?_
      have h : ((∑ i, v i : ℕ) : ℝ) ≤ (n:ℝ)*T := by exact_mod_cast (mem_filter.mp hv).2
      rw [← Real.exp_add]
      apply Real.one_le_exp
      rw [neg_div,← sub_eq_add_neg,sub_nonneg,div_le_iff₀ ht]
      exact h
    _ ≤ ∑ v ∈ box n H, exp (n:ℝ) * exp (-((∑ i, v i : ℕ) : ℝ)/T) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_pow]
      exact mul_le_mul he (mass (by omega : 0 < T) H n)
        (sum_nonneg fun _ _ ↦ (exp_pos _).le) (by positivity)
  exact_mod_cast hc

def signed {n : ℕ} (p : (Fin n → Bool) × (Fin n → ℕ)) (i : Fin n) : ℤ :=
  if p.1 i then (p.2 i:ℤ) else -(p.2 i:ℤ)

def directions (n H T : ℕ) : Finset (Fin n → ℤ) :=
  ((univ ×ˢ short n H T).image signed).erase 0

theorem directions_card (n H : ℕ) {T : ℕ} (hT : 2 ≤ T) :
    #(directions n H T) ≤ (9*T)^n := by
  unfold directions
  refine (card_erase_le ..).trans (card_image_le.trans ?_)
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  refine (Nat.mul_le_mul_left _ (short_card n H hT)).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

end AegisOmega.Annular
end
end

section
/-!
# Counting the possible centres, with the cost of an individual signed direction

The same centre can be counted more than once. The estimate is a union bound.
-/
namespace AegisOmega.Annular
open Finset Behrend
variable {n H T R : ℕ}

def dot (y : Fin n → ℕ) (v : Fin n → ℤ) := ∑ i, (y i : ℤ) * v i

def strip (H R : ℕ) (v : Fin n → ℤ) : Finset (Fin n → ℕ) :=
  (box n H).filter fun y ↦ |dot y v| ≤ R

lemma strip_card (H R : ℕ) (v : Fin n → ℤ) (hv : v ≠ 0) :
    #(strip H R v) * H ≤ H^n * (2*R+1) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let f : (Fin n → ℕ) × ℕ → (Fin n → ℕ) × ℤ :=
    fun p ↦ (Function.update p.1 i p.2, dot p.1 v)
  have hf : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    have h₀ : Function.update x i a = Function.update y i b := congrArg Prod.fst he
    have hab : a = b := by simpa only [Function.update_self] using congrFun h₀ i
    have hne (j : Fin n) (hj : j ≠ i) : x j = y j := by
      simpa only [Function.update_of_ne hj] using congrFun h₀ j
    have heq : dot x v = dot y v := congrArg Prod.snd he
    unfold dot at heq
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j ↦ (y j:ℤ) * v j)
      (mem_univ i)] at heq
    have hrest : ∑ j ∈ univ.erase i, (x j:ℤ) * v j =
        ∑ j ∈ univ.erase i, (y j:ℤ) * v j :=
      sum_congr rfl fun j hj ↦ by rw [hne j (mem_erase.mp hj).1]
    rw [hrest] at heq
    have hxy : x i = y i := by exact_mod_cast mul_right_cancel₀ hi (add_right_cancel heq)
    refine Prod.ext (funext ?_) hab
    intro j
    by_cases h : j = i
    · subst j; exact hxy
    · exact hne j h
  have hc : #((strip H R v) ×ˢ range H) ≤
      #((box n H) ×ˢ Icc (-(R:ℤ)) (R:ℤ)) := by
    apply card_le_card_of_injOn f _ hf.injOn
    rintro ⟨y,x⟩ h
    obtain ⟨hy,hx⟩ := mem_product.mp h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    refine mem_product.mpr ⟨mem_box.mpr ?_,mem_Icc.mpr (abs_le.mp h₂)⟩
    intro j
    by_cases a : j = i
    · subst j; exact (Function.update_self i x y).trans_lt (mem_range.mp hx)
    · exact (Function.update_of_ne a x y).trans_lt (mem_box.mp h₁ j)
  have hi' : #(Icc (-(R:ℤ)) (R:ℤ)) = 2*R+1 := by rw [Int.card_Icc];omega
  simpa only [card_product, card_range, hi', Behrend.card_box] using hc

def forbidden (n H T : ℕ) :=
  (directions n H T).biUnion (strip H (n*T^2))

theorem forbidden_card (n : ℕ) (ht : 2 ≤ T) (hH : 0 < H)
    (room : 4*(9*T)^n*(2*(n*T^2)+1) ≤ H) :
    4 * #(forbidden n H T) ≤ H^n := by
  have h : #(forbidden n H T) * H ≤ #(directions n H T) * (H^n * (2*(n*T^2)+1)) := calc
    _ ≤ (∑ v ∈ directions n H T, #(strip H (n*T^2) v)) * H :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ v ∈ directions n H T, #(strip H (n*T^2) v) * H := by rw [sum_mul]
    _ ≤ ∑ _v ∈ directions n H T, H^n * (2*(n*T^2)+1) := by
      apply sum_le_sum
      intro v hv
      exact strip_card _ _ _ (mem_erase.mp hv).1
    _ = _ := by rw [sum_const, smul_eq_mul]
  apply Nat.le_of_mul_le_mul_right _ hH
  calc
    _ = 4*(#(forbidden n H T)*H) := by ring
    _ ≤ 4*((9*T)^n * (H^n * (2*(n*T^2)+1))) := Nat.mul_le_mul_left _
      (h.trans (Nat.mul_le_mul_right _ (directions_card n H ht)))
    _ = H^n * (4*(9*T)^n*(2*(n*T^2)+1)) := by ring
    _ ≤ H^n * H := Nat.mul_le_mul_left _ room

end AegisOmega.Annular
end

section
/-!
# Excluding every positive integral ratio, including non-midpoints

Whichever of the two endpoints has larger coefficient is nearer to the
centre. Reflect its displacement across the centre inside the larger ball.
The strip test is only imposed at the centre.
-/
namespace AegisOmega.Annular
open Finset Behrend Band
variable {n H T : ℕ}

def disp (x y : Fin n → ℕ) (i : Fin n) : ℤ := x i - (y i : ℤ)
def sq (v : Fin n → ℤ) := ∑ i, (v i)^2

private lemma reflect_one {x y z a b : ℤ} (hb : 0 < b) (ha : b ≤ a)
    (h : (a+b)*y = a*x + b*z) :
    a*((x-y)^2 - 2*y*(x-y)) ≤ b*(z^2 - y^2) := by
  have h₀ : a*(x-y) + b*(z-y) = 0 := by linarith only [h]
  have h₁ : b*(z^2-y^2) - a*((x-y)^2 - 2*y*(x-y)) =
      b*(x+z-2*y)^2 + (a-b)*(x-y)^2 +
        (2*y-2*(x-y))*(a*(x-y)+b*(z-y)) := by ring
  rw [h₀, mul_zero, add_zero] at h₁
  apply sub_nonneg.mp
  rw [h₁]
  exact add_nonneg (mul_nonneg hb.le (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg _))

lemma nearest {x y z : Fin n → ℕ} {a b R : ℕ} (hb : 0 < b) (ha : b ≤ a)
    (h : ∀ i, (a+b)*y i = a*x i + b*z i)
    (hx : radiusSq x ≤ radiusSq y + R) (hz : radiusSq z ≤ radiusSq y + R) :
    sq (disp x y) ≤ (R:ℤ) ∧ |dot y (disp x y)| ≤ (R:ℤ) := by
  have hx' : (radiusSq x:ℤ) - radiusSq y ≤ R := by omega
  have hz' : (radiusSq z:ℤ) - radiusSq y ≤ R := by omega
  have h₁ : sq (disp x y) + 2*dot y (disp x y) ≤ (R:ℤ) := by
    apply le_trans _ hx'
    unfold sq dot disp radiusSq
    simp only [Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact le_of_eq (sum_congr rfl fun i _ ↦ by ring)
  have h₂ : sq (disp x y) - 2*dot y (disp x y) ≤ (R:ℤ) := by
    have ha' : (0:ℤ) < a := by omega
    apply le_of_mul_le_mul_left _ ha'
    calc
      _ ≤ (b:ℤ) * ((radiusSq z:ℤ) - radiusSq y) := by
        unfold sq dot disp radiusSq
        simp only [Nat.cast_sum,Nat.cast_pow,← Finset.sum_sub_distrib,Finset.mul_sum]
        refine sum_le_sum fun i _ ↦ ?_
        rw [← mul_assoc (2:ℤ)]; exact reflect_one (by omega) (by omega) (by exact_mod_cast h i)
      _ ≤ (b:ℤ) * R := mul_le_mul_of_nonneg_left hz' (by omega)
      _ ≤ (a:ℤ) * R := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h₃ : 0 ≤ sq (disp x y) := sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [abs_le]
  omega

lemma short_disp {x y : Fin n → ℕ} (hx : x ∈ box n H) (hy : y ∈ box n H) (hT : 0 < T)
    (h : sq (disp x y) ≤ (↑(n*T^2):ℤ)) (hne : x ≠ y) :
    disp x y ∈ directions n H T := by
  let v := disp x y
  let m := fun i ↦ (v i).natAbs
  have hm : m ∈ box n H := by
    apply mem_box.mpr
    intro i
    have h₁ := mem_box.mp hx i
    have h₂ := mem_box.mp hy i
    unfold m v disp
    omega
  have hsum : ∑ i, m i ≤ n*T := by
    have hsq : ∑ i, (m i)^2 ≤ n*T^2 := by
      have he : ((∑ i, (m i)^2:ℕ) : ℤ) = sq v := by
        simp [m,sq]
      exact_mod_cast (he.le.trans h)
    have he : 2*T*(∑ i, m i) ≤ ∑ i, ((m i)^2 + T^2) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have hp := sq_nonneg ((m i:ℤ) - T)
      zify
      nlinarith only [hp]
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*T by omega)
    nlinarith only [he,hsq]
  refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨(fun i ↦ decide (0 ≤ v i),m),
    mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨hm,hsum⟩⟩,?_⟩⟩
  · intro he
    apply hne
    funext i
    have hi := congrFun he i
    simp only [disp,Pi.zero_apply] at hi
    omega
  · change signed _ = v
    funext i
    simp only [signed,decide_eq_true_eq,m]
    split <;> omega

lemma centre_safe {x y z : Fin n → ℕ} {a b : ℕ}
    (hx : x ∈ box n H) (hy : y ∈ box n H) (hz : z ∈ box n H)
    (hT : 0 < T) (hs : y ∉ forbidden n H T)
    (hx' : radiusSq x ≤ radiusSq y + n*T^2) (hz' : radiusSq z ≤ radiusSq y + n*T^2)
    (ha : 0 < a) (hb : 0 < b) (h : ∀ i, (a+b)*y i = a*x i + b*z i) :
    x = y ∧ y = z := by
  rcases le_total b a with hba|hab
  · have hxy : x = y := by
      by_contra hne
      obtain ⟨hk,hd⟩ := nearest hb hba h hx' hz'
      exact hs (mem_biUnion.mpr ⟨disp x y, short_disp hx hy hT hk hne, mem_filter.mpr ⟨hy,hd⟩⟩)
    subst x
    refine ⟨rfl,funext fun i ↦ Nat.eq_of_mul_eq_mul_left hb ?_⟩
    simpa only [add_mul,add_right_inj] using h i
  · have h' : ∀ i, (b+a)*y i = b*z i + a*x i := fun i ↦ by
      rw [add_comm b, h i, add_comm]
    have hzy : z = y := by
      by_contra hne
      obtain ⟨hk,hd⟩ := nearest ha hab h' hz' hx'
      exact hs (mem_biUnion.mpr ⟨disp z y, short_disp hz hy hT hk hne, mem_filter.mpr ⟨hy,hd⟩⟩)
    subst z
    refine ⟨funext fun i ↦ Nat.eq_of_mul_eq_mul_left ha ?_,rfl⟩
    simpa only [add_mul,add_right_inj] using (h' i).symm

end AegisOmega.Annular
end

section
/-!
# A dense set without any collinear triple

Group the central three quarters of the box into intervals of squared
radii. Discard the union of thin strips only once, before pigeonholing.
The radius variation R is then a genuine multiplicative gain.
-/
noncomputable section
namespace AegisOmega.Annular
open Finset Real Behrend Band
variable {n H T : ℕ}

def FreeBand (H : ℕ) (F : Finset (Fin n → ℕ)) : Prop :=
  (∀ x ∈ F, x ∈ box n H) ∧
    ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, ∀ a b : ℕ, 0 < a → 0 < b →
      (∀ i, (a+b)*y i = a*x i + b*z i) → x = y ∧ y = z

private lemma bucket_close {a b R : ℕ} (hr : 0 < R) (h : a / R = b / R) :
    a ≤ b+R := by
  have ha := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (a / R))
  rw [h,Nat.succ_mul] at ha
  exact ha.le.trans (Nat.add_le_add_right (Nat.div_mul_le_self b R) _)

private lemma bucket_mem {R q : ℕ} (hR : 0 < R) {c r : ℝ} (hr : (R:ℝ) ≤ r)
    (hq : |(q:ℝ)-c| ≤ r) : |((q/R:ℕ):ℝ)-c/R| ≤ 2*r/R := by
  have hl : ((q/R:ℕ):ℝ)*R ≤ q := by exact_mod_cast Nat.div_mul_le_self q R
  have hu : (q:ℝ) < (((q/R:ℕ):ℝ)+1)*R := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hR).mp (Nat.lt_succ_self (q/R))
  have hr' : (0:ℝ) < R := by exact_mod_cast hR
  rw [abs_le] at hq
  rw [← mul_div_cancel_right₀ ((q/R:ℕ):ℝ) hr'.ne', ← sub_div, abs_div,abs_of_pos hr',
    div_le_div_iff_of_pos_right hr',abs_le]
  constructor <;> linarith only [hl,hu,hq,hr]

theorem dense (hn : 0 < n) (hH : 0 < H) (hT : 2 ≤ T)
    (room : 4*(9*T)^n*(2*(n*T^2)+1) ≤ H) :
    ∃ F : Finset (Fin n → ℕ),
      (↑(n*T^2):ℝ)*(H:ℝ)^n / (12 * √(n:ℝ) * H^2) ≤ #F ∧ FreeBand H F := by
  let r := √(n:ℝ) * H^2
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le
    (one_le_sqrt.mpr (by exact_mod_cast hn)) (one_le_pow₀ (by exact_mod_cast hH))
  have hr' := zero_lt_one.trans_le hr
  let c := (n:ℝ)*mean H
  let S := box n H
  let G := S.filter (fun v ↦ |(radiusSq v:ℝ) - c| ≤ r)
  have hg : (S.card:ℝ)*r^2 ≤
      (G.card:ℝ)*r^2 + ∑ v ∈ S, ((radiusSq v:ℝ)-c)^2 := by
    calc
      _ = ∑ _v ∈ S, r^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ v ∈ S, ((if |(radiusSq v:ℝ)-c| ≤ r then r^2 else 0) +
          ((radiusSq v:ℝ)-c)^2) := by
        apply sum_le_sum
        intro v _
        split_ifs with hx
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · rw [zero_add]
          have ha := pow_le_pow_left₀ hr'.le (le_of_not_ge hx) 2
          rwa [sq_abs] at ha
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  have hv : (∑ v ∈ S, ((radiusSq v:ℝ)-c)^2) ≤ (H:ℝ)^n * r^2/4 := by
    unfold r
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _), ← pow_mul]
    refine le_trans (variance n hH) ?_
    exact le_of_eq (by ring)
  have hcard : 3 * (H:ℝ)^n ≤ 4*G.card := by
    have hc : (S.card:ℝ) = (H:ℝ)^n := by simp [S]
    rw [hc] at hg
    apply le_of_mul_le_mul_right _ (pow_pos hr' 2)
    linarith only [hg,hv]
  let R := n*T^2
  have ht : 0 < T := by omega
  have hR : 0 < R := by unfold R; positivity
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hRH : R ≤ H := by
    have hp : 1 ≤ 4*(9*T)^n := by exact Nat.succ_le_of_lt (by positivity)
    exact le_trans (by unfold R; omega : R ≤ 2*(n*T^2)+1)
      ((le_mul_of_one_le_left' hp).trans room)
  have hRr : (R:ℝ) ≤ r :=
    (Nat.cast_le.mpr hRH).trans ((le_self_pow₀ (by exact_mod_cast hH : (1:ℝ) ≤ H)
      (by decide : (2:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_sqrt.mpr (by exact_mod_cast hn))))
  let B := G \ forbidden n H T
  have hB : (H:ℝ)^n ≤ 2*B.card := by
    have hd : (G.card:ℝ) ≤ (B.card:ℝ) + #(forbidden n H T) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s:=G) (t:=forbidden n H T))
    have hf : (4:ℝ) * #(forbidden n H T) ≤ (H:ℝ)^n := by
      exact_mod_cast forbidden_card n hT hH room
    linarith only [hd,hcard,hf]
  obtain ⟨J,hJ,hmap⟩ := window (c/R) (2*r/R)
    ((le_div_iff₀ hR').mpr (by linarith only [hRr,hr]))
  let f := fun a : Fin n → ℕ ↦ radiusSq a / R
  have hm : ∀ a ∈ B, f a ∈ J := fun a ha ↦
    hmap _ (bucket_mem hR hRr (mem_filter.mp (mem_sdiff.mp ha).1).2)
  have hj : J.Nonempty := by
    have hh : 0 < (B.card:ℝ) := by linarith only [hB, pow_pos (show 0 < (H:ℝ) by positivity) n]
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < B.card by exact_mod_cast hh)
    exact ⟨_,hm w hw⟩
  have hb : J.card • ((R:ℝ)*(H:ℝ)^n / (12 * √(n:ℝ) * H^2)) ≤ (B.card:ℝ) := by
    rw [nsmul_eq_mul, mul_div_assoc', mul_assoc 12, div_le_iff₀ (by positivity)]
    change (J.card:ℝ)*((R:ℝ)*(H:ℝ)^n) ≤ (B.card:ℝ) * (12*r)
    rw [← mul_div_assoc] at hJ
    have hu := (le_div_iff₀ hR').mp hJ
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (H:ℝ)^n by positivity),
      mul_le_mul_of_nonneg_right hB hr'.le]
  obtain ⟨k,_,hk⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm hj hb
  let D := B.filter (fun v ↦ f v = k)
  have hx : ∀ v ∈ D, v ∈ box n H := fun v hv ↦
    (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1
  refine ⟨D,hk,hx,?_⟩
  intro x hx' y hy' z hz' a b ha hb' h
  have hc : ∀ v ∈ D, radiusSq v ≤ radiusSq y + R := fun v hv ↦
    bucket_close hR ((mem_filter.mp hv).2.trans (mem_filter.mp hy').2.symm)
  exact centre_safe (hx x hx') (hx y hy') (hx z hz') ht
    (mem_sdiff.mp (mem_filter.mp hy').1).2 (hc x hx') (hc z hz') ha hb' h

end AegisOmega.Annular
end
end

section
/-!
# Generic propagation through the actual small quotient

The no-carry argument uses only membership of the digit box.
After that step the FreeBand condition handles all ratios at once.
-/
namespace AegisOmega.Annular
open Finset Behrend Real

lemma free_band_mod {n H L o : ℕ} {F : Finset (Fin n → ℕ)} {a : ℝ}
    (hk : a ≤ #F) (hf : FreeBand H F) (hL : 0 < L) (ho : (L * H) ^ n ≤ o) :
    ∃ S : Finset ℕ,
      (∀ e ∈ S, e < o) ∧
      a ≤ #S ∧
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ e₃ ∈ S, ∀ α α' : ℕ, 0 < α → 0 < α' → α + α' ≤ L →
        (α + α') * e₂ ≡ α * e₁ + α' * e₃ [MOD o] → e₁ = e₂ ∧ e₂ = e₃ := by
  -- `map (L * H) v` is the number with digits `v` in base `L * H`
  have h_lt (v : Fin n → ℕ) (hv : ∀ l : Fin n, v l < L * H) : map (L * H) v < o :=
    calc ∑ l : Fin n, v l * (L * H) ^ (l : ℕ) < (L * H) ^ n :=
          (finFunctionFinEquiv fun l : Fin n ↦ ⟨v l, hv l⟩).isLt
      _ ≤ o := ho
  have h_digit (v : Fin n → ℕ) (hv : v ∈ F) (l : Fin n) : v l < L * H :=
    (Behrend.mem_box.mp (hf.1 v hv) l).trans_le (Nat.le_mul_of_pos_left H hL)
  refine ⟨F.image (map (L * H)), forall_mem_image.2 fun v hv ↦ h_lt v (h_digit v hv),
    by simpa [card_image_of_injOn (map_injOn.mono h_digit)] using hk, ?_⟩
  simp only [forall_mem_image]
  intro u hu' v hv' w hw' α α' hα hα' h_sum h_cong
  have hu := Behrend.mem_box.mp (hf.1 u hu')
  have hv := Behrend.mem_box.mp (hf.1 v hv')
  have hw := Behrend.mem_box.mp (hf.1 w hw')
  -- both sides of the congruence have digits below `L * H`, so they are equal digit by digit
  have h_left (l : Fin n) : ((α + α') • v) l < L * H :=
    show (α + α') * v l < L * H by nlinarith [hv l]
  have h_right (l : Fin n) : (α • u + α' • w) l < L * H :=
    show α * u l + α' * w l < L * H by nlinarith [hu l, hw l]
  have h_mean : (α + α') • v = α • u + α' • w := by
    refine map_injOn h_left h_right (Nat.ModEq.eq_of_lt_of_lt ?_ (h_lt _ h_left) (h_lt _ h_right))
    simpa only [map_add, map_nsmul, smul_eq_mul] using h_cong
  have hcoord : ∀ i, (α+α')*v i = α*u i+α'*w i :=
    fun i ↦ by simpa only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] using congrFun h_mean i
  exact (hf.2 u hu' v hv' w hw' α α' hα hα' hcoord).imp (congrArg _) (congrArg _)

theorem short_band_mod {s u n H D : ℕ} {F : Finset (Fin n → ℕ)}
    {a : ℝ} (hk : a ≤ #F) (hf : FreeBand H F) (hus : u ≤ s)
    (hd : 0 < D) (hfit : (D * H) ^ n ≤ 2 ^ u) :
    ∃ S : Finset ℕ,
      (∀ e ∈ S, e < 2 ^ s) ∧
      a * 2 ^ (s-u) ≤ #S ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ i j : ℕ, 0 < i → 0 < j → i + j ≤ D →
        (i + j) * b ≡ i * a + j * c [MOD 2 ^ u] → a ≡ b [MOD 2 ^ u] := by
  obtain ⟨U,hU,hcard,hfree⟩ := free_band_mod hk hf hd hfit
  let M := 2 ^ u
  let R := 2 ^ (s-u)
  let p : ℕ × ℕ → ℕ := fun z => z.1 + M * z.2
  let S := (U ×ˢ range R).image p
  have hM : 0 < M := by unfold M; positivity
  have htop : M * R = 2 ^ s := by
    unfold M R
    rw [← pow_add, Nat.add_sub_of_le hus]
  have hres {z : ℕ × ℕ} (hz : z ∈ U ×ˢ range R) : p z % M = z.1 := by
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (hU _ (mem_product.mp hz).1))
  have hinj : Set.InjOn p ↑(U ×ˢ range R : Finset (ℕ × ℕ)) := by
    intro z hz w hw he
    have h₁ : z.1 = w.1 := by rw [← hres hz, ← hres hw, he]
    apply Prod.ext h₁
    unfold p at he
    rw [h₁] at he
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel he)
  have hmem {a : ℕ} (ha : a ∈ S) : a % M ∈ U := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    rw [hres hz]
    exact (mem_product.mp hz).1
  refine ⟨S, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    have hz₁ : z.1 < M := hU _ (mem_product.mp hz).1
    have hz₂ : z.2 + 1 ≤ R := mem_range.mp (mem_product.mp hz).2
    calc
      p z < M * (z.2 + 1) := by unfold p; rw [mul_add, mul_one]; omega
      _ ≤ M * R := Nat.mul_le_mul_left _ hz₂
      _ = 2 ^ s := htop
  · unfold S
    rw [card_image_of_injOn hinj,card_product,card_range]
    unfold R
    push_cast
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  · intro a ha b hb c hc i j hi hj hij h
    have hlow : (i+j) * (b%M) ≡ i * (a%M) + j * (c%M) [MOD M] :=
      (((Nat.mod_modEq b M).mul_left _).trans h).trans
        (((Nat.mod_modEq a M).mul_left _).add ((Nat.mod_modEq c M).mul_left _)).symm
    exact (hfree _ (hmem ha) _ (hmem hb) _ (hmem hc) i j hi hj hij hlow).1

end AegisOmega.Annular
end

section
/-! # Lift an arbitrary free annulus through the small quotient, including all higher digits -/
namespace New
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField AegisOmega.Annular

lemma Parameters.fibre_of_band (P : Parameters) {s u n H L : ℕ}
    {F : Finset (Fin n → ℕ)}
    (hf : FreeBand H F) (hus : u + 1 ≤ s)
    (h_room : (l₀ s * H) ^ n ≤ 2 ^ u) (hL : 2 * l₀ s * (L + 1) < 2 ^ u) :
    ∃ T : Finset (P.Φ s),
      (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      (#F : ℝ) * 2 ^ (s-u) ≤ #T ∧
      P.IsSparse s L T := by
  let g : P.Φ s := P.placeOfInt s (3 * l₀ s * P.q₀ + 1 : ℕ)
  obtain ⟨v, hv, h_order_g⟩ := P.exists_orderOf_placeClass_eq s
  let ψ : P.Φ s →* (ZMod (2 ^ (s + v)))ˣ := P.placeClass hv
  obtain ⟨S, h_lt, h_card, h_free⟩ :=
    short_band_mod (le_refl (#F:ℝ)) hf (by omega : u ≤ s) (by linarith [mul_lt_l₀ s]) h_room
  have hlt (e : ℕ) (he : e ∈ S) : e < orderOf (ψ g) := (h_lt _ he).trans_le h_order_g.ge
  -- the places `-g ^ e` are distinct modulo `2 ^ (s + v)`, and `≡ -1` modulo `3 l₀ q₀`
  let place (e : ℕ) : P.Φ s := P.placeOfInt s (-1) * g ^ e
  have h_inj : Set.InjOn place S := fun e he e' he' h ↦
    pow_injOn_Iio_orderOf (x := ψ g) (hlt e he) (hlt e' he')
      (by simpa only [map_pow] using congrArg ψ (mul_left_cancel h))
  have h_class {q : ℕ} (hq : q ∣ P.q₁ s) (hq' : q ∣ 3 * l₀ s * P.q₀) (e : ℕ) :
      P.placeClass hq (place e) = -1 := by
    rw [Units.ext_iff, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
      P.placeClass_placeOfInt isCoprime_one_left.neg_left,
      P.placeClass_placeOfInt (by simp [isCoprime_one_left]), Int.cast_natCast, Nat.cast_succ,
      (ZMod.natCast_eq_zero_iff _ q).2 hq']
    simp
  refine ⟨S.image place, forall_mem_image.2 fun e _ ↦ h_class _ (dvd_mul_left P.q₀ (3 * l₀ s)) e,
    by rwa [card_image_of_injOn h_inj], ?_⟩
  rintro ℓ hℓ hℓL i j hi hij hj φ ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', h_ratio_i, h_ratio_j⟩
  obtain ⟨e₁, he₁, rfl⟩ := mem_image.1 hσ
  obtain ⟨e₂, he₂, rfl⟩ := mem_image.1 hτ
  obtain ⟨e₃, he₃, rfl⟩ := mem_image.1 hρ
  obtain rfl | h_odd := hℓ.eq_two_or_odd'
  · -- `ℓ = 2`: modulo `3 l₀ = 3 ^ c` the ratio is `1`, so `4 ^ i ≡ 1`; but `4` has order `l₀ > i`
    set c : ℕ := Nat.log 3 s + 5
    have h_dvd : 3 ^ c ∣ P.q₁ s := Dvd.dvd.mul_left (dvd_mul_right ..) P.q₀
    have h_dvd' : 3 ^ c ∣ 3 * l₀ s * P.q₀ := ⟨P.q₀, by rw [l₀, ← pow_succ']⟩
    have h_four : (1 + 3 : ZMod (3 ^ c)) ^ i = 1 := by
      have h_sq := P.placeClass_sq_eq hℓ h_ratio_i h_dvd (.pow_right c (by norm_num))
      norm_num [map_div, h_class h_dvd h_dvd', pow_mul] at h_sq ⊢
      exact h_sq.symm
    have h_order : orderOf (1 + 3 : ZMod (3 ^ c)) = l₀ s :=
      ZMod.orderOf_one_add_prime Nat.prime_three (by norm_num) _
    linarith [orderOf_le_of_pow_eq_one hi h_four]
  · -- `ℓ` odd: modulo `2 ^ (s + v)`, the `2 j`-th power of the first ratio and the `2 i`-th
    -- power of the second are both `ℓ ^ (2 i j)`
    have h_coprime_two (k : ℕ) : ℓ.Coprime (2 ^ k) := .pow_right _ (by simpa using h_odd)
    have h_sq_i : (ψ (place e₂ / place e₁)).val ^ 2 = (ℓ : ZMod (2 ^ (s + v))) ^ (2 * i) :=
      P.placeClass_sq_eq hℓ h_ratio_i hv (h_coprime_two _)
    have h_sq_j : (ψ (place e₃ / place e₁)).val ^ 2 = (ℓ : ZMod (2 ^ (s + v))) ^ (2 * j) :=
      P.placeClass_sq_eq hℓ h_ratio_j hv (h_coprime_two _)
    have h_rel : ψ (place e₂ / place e₁) ^ (2 * j) = ψ (place e₃ / place e₁) ^ (2 * i) := by
      simp only [Units.ext_iff, Units.val_pow_eq_pow_val, pow_mul _ 2, h_sq_i, h_sq_j]
      ring
    -- compare exponents of `g`: `2 j e₂ ≡ 2 (j - i) e₁ + 2 i e₃`
    obtain ⟨a, ha, rfl⟩ : ∃ a > 0, a + i = j := ⟨j - i, by omega, by omega⟩
    have h_cong : (2 * a + 2 * i) * e₂ ≡ 2 * a * e₁ + 2 * i * e₃ [MOD orderOf (ψ g)] := by
      have h_ψ (e : ℕ) : ψ (place e / place e₁) = ψ g ^ e / ψ g ^ e₁ := by
        simp only [place, mul_div_mul_left_eq_div, map_div, map_pow]
      exact modEq_orderOf_of_div_pow_eq (by rwa [← h_ψ e₂, ← h_ψ e₃, ← mul_add])
    have hmod : 2 * 2 ^ u ∣ orderOf (ψ g) := by
      rw [show orderOf (ψ g) = 2 ^ s from h_order_g, ← pow_succ']
      exact pow_dvd_pow _ hus
    have hsmall : (a+i) * e₂ ≡ a * e₁ + i * e₃ [MOD 2 ^ u] := by
      apply Nat.ModEq.mul_left_cancel' (by norm_num : (2:ℕ) ≠ 0)
      rw [← mul_assoc, mul_add 2 a i, mul_add 2, ← mul_assoc, ← mul_assoc 2 i]
      exact h_cong.of_dvd hmod
    have hlow := h_free e₁ he₁ e₂ he₂ e₃ he₃ a i ha hi hj.le hsmall
    have hd : 2 ^ (u+1) ∣ P.q₁ s :=
      (pow_dvd_pow 2 (by omega : u+1 ≤ s+1)).trans P.two_pow_dvd_q₁
    let ψ₀ : P.Φ s →* (ZMod (2 ^ (u+1)))ˣ := P.placeClass hd
    have hz : ψ₀ g ^ 2 ^ u = 1 := by
      have ht : Fintype.card (ZMod (2 ^ (u+1)))ˣ = 2 ^ u := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]
        simp
      simpa only [ht] using pow_card_eq_one (x := ψ₀ g)
    have heq : ψ₀ g ^ e₁ = ψ₀ g ^ e₂ := pow_eq_pow_of_modEq hlow hz
    have hh : P.placeClass hd (place e₂ / place e₁) = 1 := by
      change ψ₀ (place e₂ / place e₁) = 1
      simp [place, heq]
    have h_pow : (ℓ : ZMod (2 ^ (u + 1))) ^ (2 * i) = 1 := by
      simpa [hh] using (P.placeClass_sq_eq hℓ h_ratio_i hd (h_coprime_two _)).symm
    have h_order : 2 ^ u ≤ (ℓ + 1) * (2 * i) :=
      two_pow_le_of_pow_eq_one (q := ℓ) hℓ.one_lt (by omega) (by simpa using h_pow)
    have h_small : (ℓ + 1) * (2 * i) ≤ (L + 1) * (2 * l₀ s) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [h_order, h_small, hL]

end New
end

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

/-
Copyright 2026 Anthropic, PBC.
Licensed under the Apache License, Version 2.0.
Adapted from the proof of Parameters.exists_large_isSparse in
lsernau/grh-lean @ 72fead102f663d5c7a407964a13dc0cf9d977207
grh/src/New/Reduction/Data/Existence.lean (readable edition of Alpöge).
The small quotient, fibre count and reduction of the congruence are additions.
-/
public import FormalConjecturesUtil.AegisQ20.AegisSplitScaleV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# All lifts of short exponents

Build a sphere only in the quotient of order 2^u. The two signs cost
one bit when squaring, paid in the ambient tower. Equal low residues
already contradict the order bound modulo 2^(u+1).
-/
namespace New
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

theorem short_exponents {s u n H D : ℕ} (hus : u ≤ s)
    (hd : 0 < D) (hfit : (D * H) ^ n ≤ 2 ^ u) :
    ∃ S : Finset ℕ,
      (∀ e ∈ S, e < 2 ^ s) ∧
      (H ^ n / (n * H ^ 2) : ℝ) * 2 ^ (s-u) ≤ #S ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ i j : ℕ, 0 < i → 0 < j → i + j ≤ D →
        (i + j) * b ≡ i * a + j * c [MOD 2 ^ u] → a ≡ b [MOD 2 ^ u] := by
  obtain ⟨U,hU,hcard,hfree⟩ := exists_three_term_free hd hfit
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

/-- The loss from the Behrend cube depends on the range of the primes,
while all remaining bits of the original tower are retained. -/
lemma Parameters.sparse_fibre (P : Parameters) {s u n H L : ℕ} (hus : u + 1 ≤ s)
    (h_room : (l₀ s * H) ^ n ≤ 2 ^ u) (hL : 2 * l₀ s * (L + 1) < 2 ^ u) :
    ∃ T : Finset (P.Φ s),
      (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      (H ^ n / (n * H ^ 2) : ℝ) * 2 ^ (s-u) ≤ #T ∧
      P.IsSparse s L T := by
  let g : P.Φ s := P.placeOfInt s (3 * l₀ s * P.q₀ + 1 : ℕ)
  obtain ⟨v, hv, h_order_g⟩ := P.exists_orderOf_placeClass_eq s
  let ψ : P.Φ s →* (ZMod (2 ^ (s + v)))ˣ := P.placeClass hv
  obtain ⟨S, h_lt, h_card, h_free⟩ :=
    short_exponents (by omega : u ≤ s) (by linarith [mul_lt_l₀ s]) h_room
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

#print axioms short_exponents
#print axioms Parameters.sparse_fibre

end New

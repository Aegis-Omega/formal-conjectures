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

/- AEGIS Q20, local arithmetic extension over 08fddd4a. Geometric inputs
via the formalization by Anthropic PBC of Alpöge et al., 72fead10. -/
module

public import FormalConjecturesUtil.AegisQ20.AegisRadixScaleV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! Strict sparse-fibre selection in Q20. We use short_order and
Parameters.sparse_fibre with the original universal exponent quantifier. -/
namespace AegisOmega.Radix
open Real Filter New Finset AegisOmega.Discrete.Lift
noncomputable section

variable {C y : ℝ}

lemma Room.parameters (h : Room C y) {u : ℕ}
    (hlo : exp (10*y) ≤ (2:ℝ)^u)
    (hhi : (2:ℝ)^u ≤ 600000*y*exp (10*y)) :
    ∃ n H : ℕ, 0 < n ∧ 0 < H ∧ (H*(C*y))^n ≤ (2:ℝ)^u ∧
      (2:ℝ)^u ≤ exp 1 * (H:ℝ)^n * (C*y)^n ∧
      (n:ℝ) ≤ C*y ∧ (H:ℝ)^2 ≤ exp (width C y) ∧
      (C*y)^n ≤ exp (width C y + tax C y) := by
  obtain ⟨n,hn₂,hnD,hnT,hnW⟩ := h.dimension
  have hn : 0 < n := by omega
  have hy := h.large
  have hD : 1 ≤ C*y := by linarith only [h.D,hy]
  have hD' := zero_lt_one.trans_le hD
  have hV : 600000*y ≤ (C*y)^n := by
    calc
      600000*y ≤ (1000*y)^2 := by
        linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ y by linarith only [hy]),hy]
      _ ≤ (C*y)^2 := pow_le_pow_left₀ (by linarith only [hy]) h.D 2
      _ ≤ _ := pow_le_pow_right₀ hD hn₂
  have hcost : (C*y)^n ≤ exp (width C y + tax C y) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow]
    exact hnT
  have hm : (n:ℝ)^n * (C*y)^n ≤ (2:ℝ)^u := by
    refine le_trans ?_ hlo
    have hb := h.small
    unfold budget at hb
    have hw := (pow_le_pow_left₀ (by positivity) hnD n).trans hcost
    refine (mul_le_mul hw hcost (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [hb,h.log_min,hy]
  have hf := hhi.trans (mul_le_mul_of_nonneg_right hV (exp_pos _).le)
  obtain ⟨H,hp,hfit,hround,hside⟩ := fit_block hn hD' hm hf
  refine ⟨n,H,hn,hp,hfit,hround,hnD,?_,hcost⟩
  apply le_of_pow_le_pow_left₀ hn.ne' (exp_pos _).le
  rw [pow_right_comm _ 2 n]
  apply (pow_le_pow_left₀ (by positivity) hside 2).trans
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [hnW]

lemma Room.charge (h : Room C y) {s n H : ℕ}
    (hL : (l₀ s:ℝ) ≤ C*y) (hn : (n:ℝ) ≤ C*y)
    (hside : (H:ℝ)^2 ≤ exp (width C y))
    (hcost : (C*y)^n ≤ exp (width C y + tax C y)) :
    3*(l₀ s:ℝ)*n * (exp 1 * (C*y)^n) * H^2 ≤ exp (budget C y)^6 := by
  have hD : 3 ≤ C*y := by linarith only [h.D,h.large]
  have hD' : C*y = exp (tax C y) := (Real.exp_log (by linarith only [hD])).symm
  have hD₀ : 0 < C*y := by linarith only [hD]
  calc
    _ ≤ C*y*(C*y)*(C*y) * (exp 1 * exp (width C y + tax C y)) *
        exp (width C y) := by gcongr
    _ ≤ _ := by
      rw [hD', ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add,← exp_nat_mul,exp_le_exp]
      unfold budget
      push_cast
      linarith only [h.log_min]

theorem sparse {P : Parameters} (h : Room C y)
    (hbig : 2e6*y ≤ exp (fibreBudget y)) (hsmall : fibreBudget y ≤ y) :
    P.SparseScale y (exp (budget C y)) := by
  intro m r s hm hm' hr hp hs
  obtain ⟨u,hu,hL,hlo,hhi⟩ := short_order h.large hm hr hp hs hbig hsmall
  obtain ⟨n,H,hn,hp',hfit,hround,hnD,hside,hcost⟩ := h.parameters hlo hhi
  have hl := h.coeff_bound (s:=s) (by omega) hm' hp
  have hfit' : (l₀ s * H)^n ≤ 2^u := by
    rify
    rw [mul_comm]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity)) n).trans hfit
  obtain ⟨T,hc,hcard,ht⟩ := P.sparse_fibre hu hfit' hL
  refine ⟨T,hc,?_,ht⟩
  have hb := h.charge hl hnD hside hcost
  have hD : 0 < C*y := by linarith only [h.D,h.large]
  calc
    (towerDeg s : ℝ) = 3 * l₀ s * 2^s := by simp [towerDeg_eq]
    _ = 3*l₀ s * (2^u * 2^(s-u)) := by rw [← pow_add,Nat.add_sub_of_le (by omega : u ≤ s)]
    _ ≤ 3*l₀ s * (exp 1 * (H:ℝ)^n * (C*y)^n * 2^(s-u)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hround (by positivity)) (by positivity)
    _ = (H:ℝ)^n / (n*H^2) * 2^(s-u) *
        (3*(l₀ s:ℝ)*n * (exp 1 * (C*y)^n) * H^2) := by field
    _ ≤ #T * exp (budget C y)^6 := by gcongr

#print axioms sparse
end
end AegisOmega.Radix

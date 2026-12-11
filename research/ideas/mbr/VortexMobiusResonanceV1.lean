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

import Mathlib

/-!
# AEGIS Ω — Möbius Binary Resonance (MBR), formal layer

Binary signals `r_d(n) = (−1)^⌊n/d⌋` (a ±1 square wave of period `2d`).

* `resonance` (**binary resonance law**, general proof): over one common period `2·lcm(d,e)`,
  `∑ r_d(n) r_e(n) = 2·gcd(d,e)` if `v₂(d) = v₂(e)`, and `0` otherwise.
  Equivalently the mean is `gcd(d,e)²/(de)` or `0`.
* `psi_moebius`, `B_moebius`: `ψ(n) − 2ψ(n/2) = −∑_{d ≤ n} μ(d) log d · (⌊n/d⌋ mod 2)`.
* `window`, `energy_le`: elementary Gram bound for `∑_{n<N} (∑_{d ≤ R} a_d r_d(n))²`.

The large sieve inequality is **not** in Mathlib; the large-sieve extension (`R` up to `N^{2/3}`)
is recorded in `REZULTATI.md` as a dependency, not proved here.
-/

namespace VortexIdeas.MobiusResonanceV1

open Finset

/-- Binary signal `r_d(n) = (−1)^⌊n/d⌋`. -/
def r (d n : ℕ) : ℤ := (-1) ^ (n / d)

lemma alt_sum (k : ℕ) : ∑ a ∈ range k, (-1 : ℤ) ^ a = ((k % 2 : ℕ) : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_one_pow]
      have h1 : k % 2 = 0 := Nat.even_iff.1 h
      have h2 : (k + 1) % 2 = 1 := by omega
      rw [h1, h2]; norm_num
    · rw [h.neg_one_pow]
      have h1 : k % 2 = 1 := Nat.odd_iff.1 h
      have h2 : (k + 1) % 2 = 0 := by omega
      rw [h1, h2]; norm_num

lemma sq_neg_one_pow (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- For odd `d`, `r_d(m) = (−1)^m · (−1)^(m mod d)`. -/
lemma r_odd {d : ℕ} (hd : Odd d) (m : ℕ) : r d m = (-1) ^ m * (-1) ^ (m % d) := by
  have h1 : (-1 : ℤ) ^ m = (-1) ^ (m / d) * (-1) ^ (m % d) := by
    conv_lhs => rw [← Nat.div_add_mod m d]
    rw [pow_add, pow_mul, hd.neg_one_pow]
  rw [h1, r, mul_assoc, sq_neg_one_pow, mul_one]

lemma neg_one_pow_mod_even {P : ℕ} (hP : Even P) (m : ℕ) : (-1 : ℤ) ^ m = (-1) ^ (m % P) := by
  conv_lhs => rw [← Nat.mod_add_div m P]
  rw [pow_add, (hP.mul_right _).neg_one_pow, mul_one]

/-- `r_d` has period `2d`. -/
lemma r_mod {d : ℕ} (hd : 0 < d) (m : ℕ) : r d m = r d (m % (2 * d)) := by
  unfold r
  have : m / d = m % (2 * d) / d + 2 * (m / (2 * d)) := by
    conv_lhs => rw [← Nat.mod_add_div m (2 * d)]
    rw [show 2 * d * (m / (2 * d)) = d * (2 * (m / (2 * d))) by ring,
      Nat.add_mul_div_left _ _ hd]
  rw [this, pow_add, pow_mul]; norm_num

/-- Chinese remainder theorem as a sum identity. -/
lemma crt_sum {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hco : Nat.Coprime p q) (f g : ℕ → ℤ) :
    ∑ m ∈ range (p * q), f (m % p) * g (m % q) = (∑ a ∈ range p, f a) * (∑ b ∈ range q, g b) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => (Nat.chineseRemainder hco x.1 x.2 : ℕ))
    (fun m => (m % p, m % q)) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact mem_range.2 (Nat.chineseRemainder_lt_mul hco _ _ hp.ne' hq.ne')
  · intro m _
    exact mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ hp), mem_range.2 (Nat.mod_lt _ hq)⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    refine Prod.ext ?_ ?_
    · show (Nat.chineseRemainder hco x.1 x.2 : ℕ) % p = x.1
      rw [(Nat.chineseRemainder hco x.1 x.2).2.1, Nat.mod_eq_of_lt (mem_range.1 h1)]
    · show (Nat.chineseRemainder hco x.1 x.2 : ℕ) % q = x.2
      rw [(Nat.chineseRemainder hco x.1 x.2).2.2, Nat.mod_eq_of_lt (mem_range.1 h2)]
  · intro m hm
    have h1 : (Nat.chineseRemainder hco (m % p) (m % q) : ℕ) ≡ m [MOD p] :=
      (Nat.chineseRemainder hco _ _).2.1.trans (Nat.mod_modEq m p)
    have h2 : (Nat.chineseRemainder hco (m % p) (m % q) : ℕ) ≡ m [MOD q] :=
      (Nat.chineseRemainder hco _ _).2.2.trans (Nat.mod_modEq m q)
    have h3 := (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨h1, h2⟩
    have hlt := Nat.chineseRemainder_lt_mul hco (m % p) (m % q) hp.ne' hq.ne'
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (mem_range.1 hm)] at h3
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    rw [(Nat.chineseRemainder hco x.1 x.2).2.1, (Nat.chineseRemainder hco x.1 x.2).2.2,
      Nat.mod_eq_of_lt (mem_range.1 h1), Nat.mod_eq_of_lt (mem_range.1 h2)]

lemma coprime_two_of_odd {d : ℕ} (hd : Odd d) : Nat.Coprime d 2 :=
  Nat.coprime_comm.1 (Nat.prime_two.coprime_iff_not_dvd.2 hd.not_two_dvd_nat)

lemma sum_two_blocks (e : ℕ) : ∑ b ∈ range (2 * e), (-1 : ℤ) ^ (b % e) = 2 * ((e % 2 : ℕ) : ℤ) := by
  rw [show 2 * e = e + e by ring, Finset.sum_range_add]
  have h1 : ∑ b ∈ range e, (-1 : ℤ) ^ (b % e) = ∑ b ∈ range e, (-1 : ℤ) ^ b :=
    Finset.sum_congr rfl fun b hb => by rw [Nat.mod_eq_of_lt (mem_range.1 hb)]
  have h2 : ∑ i ∈ range e, (-1 : ℤ) ^ ((e + i) % e) = ∑ b ∈ range e, (-1 : ℤ) ^ b :=
    Finset.sum_congr rfl fun i hi => by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.1 hi)]
  rw [h1, h2, alt_sum]; ring

/-- Coprime, both odd: one period sums to `2`. -/
lemma res_odd_odd {d e : ℕ} (hd : Odd d) (he : Odd e) (hco : Nat.Coprime d e) :
    ∑ m ∈ range (2 * (d * e)), r d m * r e m = 2 := by
  have hpt : ∀ m, r d m * r e m = (-1 : ℤ) ^ (m % d) * (-1) ^ ((m % (2 * e)) % e) := by
    intro m
    rw [r_odd hd, r_odd he, Nat.mod_mod_of_dvd m (dvd_mul_left e 2)]
    calc (-1 : ℤ) ^ m * (-1) ^ (m % d) * ((-1) ^ m * (-1) ^ (m % e))
        = ((-1) ^ m * (-1) ^ m) * ((-1) ^ (m % d) * (-1) ^ (m % e)) := by ring
      _ = _ := by rw [sq_neg_one_pow, one_mul]
  have hco2 : Nat.Coprime d (2 * e) := Nat.Coprime.mul_right (coprime_two_of_odd hd) hco
  rw [Finset.sum_congr rfl fun m _ => hpt m, show 2 * (d * e) = d * (2 * e) by ring,
    crt_sum hd.pos (by have := he.pos; omega) hco2 (fun a => (-1 : ℤ) ^ a)
      (fun b => (-1 : ℤ) ^ (b % e)), alt_sum, sum_two_blocks, Nat.odd_iff.1 hd, Nat.odd_iff.1 he]
  norm_num

lemma sum_r_alt_even {d : ℕ} (hd : 0 < d) (hev : Even d) :
    ∑ a ∈ range (2 * d), r d a * (-1) ^ a = 0 := by
  rw [show 2 * d = d + d by ring, Finset.sum_range_add]
  have h1 : ∑ a ∈ range d, r d a * (-1) ^ a = ∑ a ∈ range d, (-1 : ℤ) ^ a :=
    Finset.sum_congr rfl fun a ha => by
      rw [r, Nat.div_eq_of_lt (mem_range.1 ha), pow_zero, one_mul]
  have h2 : ∑ i ∈ range d, r d (d + i) * (-1) ^ (d + i) = -∑ a ∈ range d, (-1 : ℤ) ^ a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : (d + i) / d = 1 := by
      rw [Nat.add_comm, Nat.add_div_right i hd, Nat.div_eq_of_lt (mem_range.1 hi)]
    rw [r, this, pow_add, hev.neg_one_pow]; ring
  rw [h1, h2, alt_sum, Nat.even_iff.1 hev]; simp

/-- Coprime, `d` even and `e` odd: one period sums to `0`. -/
lemma res_even_odd {d e : ℕ} (hd : 0 < d) (hev : Even d) (he : Odd e) (hco : Nat.Coprime d e) :
    ∑ m ∈ range (2 * (d * e)), r d m * r e m = 0 := by
  have hpt : ∀ m, r d m * r e m =
      (r d (m % (2 * d)) * (-1) ^ (m % (2 * d))) * (-1 : ℤ) ^ (m % e) := by
    intro m
    rw [r_odd he, ← r_mod hd, ← neg_one_pow_mod_even (even_two_mul d)]
    calc r d m * ((-1) ^ m * (-1) ^ (m % e)) = r d m * ((-1) ^ m * (-1 : ℤ) ^ m) * (-1) ^ m
          * (-1) ^ (m % e) := by rw [sq_neg_one_pow]; ring
      _ = _ := by rw [sq_neg_one_pow]; ring
  have hco2 : Nat.Coprime (2 * d) e :=
    Nat.Coprime.mul_left (Nat.coprime_comm.1 (coprime_two_of_odd he)) hco
  rw [Finset.sum_congr rfl fun m _ => hpt m, show 2 * (d * e) = (2 * d) * e by ring,
    crt_sum (by omega) he.pos hco2 (fun a => r d a * (-1) ^ a) (fun b => (-1 : ℤ) ^ b),
    sum_r_alt_even hd hev, zero_mul]

lemma sum_div_rep (g M : ℕ) (hg : 0 < g) (f : ℕ → ℤ) :
    ∑ n ∈ range (g * M), f (n / g) = g * ∑ m ∈ range M, f m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show g * (M + 1) = g * M + g by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    have : ∀ i ∈ range g, f ((g * M + i) / g) = f M := fun i hi => by
      rw [show g * M + i = i + M * g by ring, Nat.add_mul_div_right _ _ hg,
        Nat.div_eq_of_lt (mem_range.1 hi), zero_add]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_range, nsmul_eq_mul]
    ring

lemma r_scale (g d n : ℕ) : r (g * d) n = r d (n / g) := by
  rw [r, r, Nat.div_div_eq_div_mul]

/-- **Binary resonance law** (general). Over one common period `2·lcm(d, e)`:
`∑ r_d r_e = 2·gcd(d,e)` when `v₂(d) = v₂(e)`, else `0`. -/
theorem resonance {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ∑ n ∈ range (2 * Nat.lcm d e), r d n * r e n =
      if padicValNat 2 d = padicValNat 2 e then 2 * (Nat.gcd d e : ℤ) else 0 := by
  set g := Nat.gcd d e with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  set d' := d / g
  set e' := e / g
  have hdd : d = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
  have hee : e = g * e' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
  have hco : Nat.Coprime d' e' := Nat.coprime_div_gcd_div_gcd hg
  have hd' : 0 < d' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hdd; omega
  have he' : 0 < e' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hee; omega
  have hlcm : 2 * Nat.lcm d e = g * (2 * (d' * e')) := by
    rw [hdd, hee, Nat.lcm_mul_left, hco.lcm_eq_mul]; ring
  have hred : ∑ n ∈ range (2 * Nat.lcm d e), r d n * r e n =
      g * ∑ m ∈ range (2 * (d' * e')), r d' m * r e' m := by
    rw [hlcm, ← sum_div_rep g _ hg (fun m => r d' m * r e' m)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hdd, hee, r_scale, r_scale]
  have hv : (padicValNat 2 d = padicValNat 2 e) ↔ (padicValNat 2 d' = padicValNat 2 e') := by
    rw [hdd, hee, padicValNat.mul hg.ne' hd'.ne', padicValNat.mul hg.ne' he'.ne']
    omega
  rw [hred, if_congr hv rfl rfl]
  rcases Nat.even_or_odd d' with hde | hdo <;> rcases Nat.even_or_odd e' with hee' | heo
  · exact absurd hco (Nat.not_coprime_of_dvd_of_dvd (by norm_num) (even_iff_two_dvd.1 hde)
      (even_iff_two_dvd.1 hee'))
  · have h1 : 1 ≤ padicValNat 2 d' := one_le_padicValNat_of_dvd hd'.ne' (even_iff_two_dvd.1 hde)
    have h2 : padicValNat 2 e' = 0 := padicValNat.eq_zero_of_not_dvd heo.not_two_dvd_nat
    rw [if_neg (by omega), res_even_odd hd' hde heo hco, mul_zero]
  · have h1 : padicValNat 2 d' = 0 := padicValNat.eq_zero_of_not_dvd hdo.not_two_dvd_nat
    have h2 : 1 ≤ padicValNat 2 e' := one_le_padicValNat_of_dvd he'.ne' (even_iff_two_dvd.1 hee')
    have hs : ∑ m ∈ range (2 * (d' * e')), r d' m * r e' m =
        ∑ m ∈ range (2 * (e' * d')), r e' m * r d' m := by
      rw [Nat.mul_comm d' e']; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    rw [if_neg (by omega), hs, res_even_odd he' hee' hdo hco.symm, mul_zero]
  · have h1 : padicValNat 2 d' = 0 := padicValNat.eq_zero_of_not_dvd hdo.not_two_dvd_nat
    have h2 : padicValNat 2 e' = 0 := padicValNat.eq_zero_of_not_dvd heo.not_two_dvd_nat
    rw [if_pos (by omega), res_odd_odd hdo heo hco]
    ring

/-! ## Exact Möbius transform of the binary defect -/

section Transform
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- Chebyshev `ψ(n) = ∑_{k ≤ n} Λ(k)`. -/
noncomputable def psiN (n : ℕ) : ℝ := ∑ k ∈ Ioc 0 n, Λ k

/-- `ψ(n) = −∑_{d ≤ n} μ(d) log d ⌊n/d⌋`. -/
theorem psi_moebius (n : ℕ) :
    psiN n = -∑ d ∈ Ioc 0 n, (μ d : ℝ) * Real.log d * ((n / d : ℕ) : ℝ) := by
  have h2 := sum_Ioc_mul_zeta_eq_sum (pmul (μ : ArithmeticFunction ℝ) log) n
  have h3 : ∀ k, ((pmul (μ : ArithmeticFunction ℝ) log) * ζ) k = -Λ k := by
    intro k
    rw [coe_mul_zeta_apply, ← sum_moebius_mul_log_eq]
    exact Finset.sum_congr rfl fun d _ => by rw [pmul_apply, intCoe_apply]
  simp_rw [h3, Finset.sum_neg_distrib, pmul_apply, intCoe_apply, log_apply] at h2
  rw [psiN]; linarith

/-- The binary defect `B(n) = ψ(n) − 2ψ(n/2)`. -/
noncomputable def B (n : ℕ) : ℝ := psiN n - 2 * psiN (n / 2)

/-- **MBR transform**: `B(n) = −∑_{d ≤ n} μ(d) log d · (⌊n/d⌋ mod 2)`. -/
theorem B_moebius (n : ℕ) :
    B n = -∑ d ∈ Ioc 0 n, (μ d : ℝ) * Real.log d * (((n / d) % 2 : ℕ) : ℝ) := by
  rw [B, psi_moebius, psi_moebius]
  have hext : ∑ d ∈ Ioc 0 (n / 2), (μ d : ℝ) * Real.log d * ((n / 2 / d : ℕ) : ℝ) =
      ∑ d ∈ Ioc 0 n, (μ d : ℝ) * Real.log d * ((n / 2 / d : ℕ) : ℝ) := by
    refine Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.div_le_self n 2)) fun d hd hnd => ?_
    simp only [Finset.mem_Ioc, not_and, not_le] at hd hnd
    rw [Nat.div_eq_of_lt (hnd hd.1)]; simp
  rw [hext]
  have hpt : ∀ d ∈ Ioc 0 n, (μ d : ℝ) * Real.log d * ((n / d : ℕ) : ℝ) -
      2 * ((μ d : ℝ) * Real.log d * ((n / 2 / d : ℕ) : ℝ)) =
      (μ d : ℝ) * Real.log d * (((n / d) % 2 : ℕ) : ℝ) := by
    intro d _
    have h : n / d = 2 * (n / 2 / d) + (n / d) % 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_add_mod _ 2).symm
    have hc : ((n / d : ℕ) : ℝ) = 2 * ((n / 2 / d : ℕ) : ℝ) + (((n / d) % 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [hc]; ring
  rw [← Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- **Second dilation**: `H(n) = B(2n) − B(n) = ψ(2n) − 3ψ(n) + 2ψ(n/2)`. -/
theorem H_eq (n : ℕ) : B (2 * n) - B n = psiN (2 * n) - 3 * psiN n + 2 * psiN (n / 2) := by
  rw [B, B, Nat.mul_div_cancel_left n two_pos]; ring

end Transform

/-! ## Elementary Gram bound (no large sieve) -/

lemma r_add_period {d : ℕ} (hd : 0 < d) (n k : ℕ) : r d (n + 2 * d * k) = r d n := by
  unfold r
  rw [show n + 2 * d * k = n + d * (2 * k) by ring, Nat.add_mul_div_left _ _ hd, pow_add, pow_mul]
  norm_num

lemma prod_period {d e : ℕ} (hd : 0 < d) (he : 0 < e) (n : ℕ) :
    r d (n + 2 * Nat.lcm d e) * r e (n + 2 * Nat.lcm d e) = r d n * r e n := by
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_left d e
  obtain ⟨l, hl⟩ := Nat.dvd_lcm_right d e
  have h1 : r d (n + 2 * Nat.lcm d e) = r d n := by
    rw [hk, show 2 * (d * k) = 2 * d * k by ring, r_add_period hd]
  have h2 : r e (n + 2 * Nat.lcm d e) = r e n := by
    rw [hl, show 2 * (e * l) = 2 * e * l by ring, r_add_period he]
  rw [h1, h2]

lemma periodic_rep {f : ℕ → ℤ} {L : ℕ} (hf : ∀ n, f (n + L) = f n) (n k : ℕ) :
    f (n + L * k) = f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [show n + L * (k + 1) = (n + L * k) + L by ring, hf, ih]

lemma sum_full_periods {f : ℕ → ℤ} {L : ℕ} (hf : ∀ n, f (n + L) = f n) (q : ℕ) :
    ∑ n ∈ range (L * q), f n = q * ∑ n ∈ range L, f n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show L * (q + 1) = L * q + L by ring, Finset.sum_range_add, ih]
    have : ∑ i ∈ range L, f (L * q + i) = ∑ i ∈ range L, f i :=
      Finset.sum_congr rfl fun i _ => by rw [show L * q + i = i + L * q by ring, periodic_rep hf]
    rw [this]; push_cast; ring

/-- A `±1`-bounded `L`-periodic signal: the window sum deviates from `N`·(mean) by `≤ 2L`. -/
lemma window {f : ℕ → ℤ} {L : ℕ} (hL : 0 < L) (hf : ∀ n, f (n + L) = f n)
    (hb : ∀ n, |f n| ≤ 1) (N : ℕ) :
    |(L : ℤ) * ∑ n ∈ range N, f n - N * ∑ n ∈ range L, f n| ≤ 2 * (L : ℤ) ^ 2 := by
  have hN : N = L * (N / L) + N % L := (Nat.div_add_mod N L).symm
  have hsum : ∑ n ∈ range N, f n =
      ((N / L : ℕ) : ℤ) * ∑ n ∈ range L, f n + ∑ i ∈ range (N % L), f i := by
    conv_lhs => rw [hN]
    rw [Finset.sum_range_add, sum_full_periods hf]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [show L * (N / L) + i = i + L * (N / L) by ring, periodic_rep hf]
  have hT : |∑ i ∈ range (N % L), f i| ≤ ((N % L : ℕ) : ℤ) := by
    calc _ ≤ ∑ i ∈ range (N % L), |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range (N % L), (1 : ℤ) := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by simp
  have hP : |∑ n ∈ range L, f n| ≤ (L : ℤ) := by
    calc _ ≤ ∑ i ∈ range L, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range L, (1 : ℤ) := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by simp
  have hρ : ((N % L : ℕ) : ℤ) ≤ L := by exact_mod_cast (Nat.mod_lt N hL).le
  have hρ0 : (0 : ℤ) ≤ ((N % L : ℕ) : ℤ) := by positivity
  have hL0 : (0 : ℤ) ≤ L := by positivity
  have hNc : (N : ℤ) = L * ((N / L : ℕ) : ℤ) + ((N % L : ℕ) : ℤ) := by exact_mod_cast hN
  rw [hsum, hNc]
  set P := ∑ n ∈ range L, f n
  set T := ∑ i ∈ range (N % L), f i
  set ρ : ℤ := ((N % L : ℕ) : ℤ)
  have e : (L : ℤ) * (((N / L : ℕ) : ℤ) * P + T) - (L * ((N / L : ℕ) : ℤ) + ρ) * P =
      L * T - ρ * P := by ring
  rw [e]
  obtain ⟨hT1, hT2⟩ := abs_le.1 hT
  obtain ⟨hP1, hP2⟩ := abs_le.1 hP
  refine abs_le.2 ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hT1 hL0, mul_le_mul_of_nonneg_left hP2 hρ0,
      mul_le_mul_of_nonneg_left hρ hL0]
  · nlinarith [mul_le_mul_of_nonneg_left hT2 hL0, mul_le_mul_of_nonneg_left hP1 hρ0,
      mul_le_mul_of_nonneg_left hρ hL0]

lemma abs_r_mul (d e n : ℕ) : |r d n * r e n| ≤ 1 :=
  le_of_eq (by rw [r, r, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, mul_one])

/-- **Pair bound** from the resonance law: `|∑_{n<N} r_d r_e| ≤ N·gcd²/(de) + 4de`. -/
theorem pair_bound {d e : ℕ} (hd : 0 < d) (he : 0 < e) (N : ℕ) :
    |((∑ n ∈ range N, r d n * r e n : ℤ) : ℝ)| ≤
      N * ((Nat.gcd d e : ℝ) ^ 2 / (d * e)) + 4 * (d * e) := by
  have hl : 0 < Nat.lcm d e := Nat.lcm_pos hd he
  have hw := window (by omega : 0 < 2 * Nat.lcm d e) (fun n => prod_period hd he n)
    (fun n => abs_r_mul d e n) N
  have hres := resonance hd he
  set P : ℤ := ∑ n ∈ range (2 * Nat.lcm d e), r d n * r e n
  set T : ℤ := ∑ n ∈ range N, r d n * r e n
  have hP0 : (0 : ℝ) ≤ P := by
    have : (0 : ℤ) ≤ P := by rw [hres]; split_ifs <;> positivity
    exact_mod_cast this
  have hP2 : (P : ℝ) ≤ 2 * Nat.gcd d e := by
    have : P ≤ 2 * (Nat.gcd d e : ℤ) := by rw [hres]; split_ifs <;> simp
    exact_mod_cast this
  have hgl : (Nat.gcd d e : ℝ) * Nat.lcm d e = d * e := by exact_mod_cast Nat.gcd_mul_lcm d e
  have hlcm_le : (Nat.lcm d e : ℝ) ≤ d * e := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hd he) (Nat.lcm_dvd_mul d e)
  have hw' : |(2 * (Nat.lcm d e : ℝ)) * T - N * P| ≤ 2 * (2 * (Nat.lcm d e : ℝ)) ^ 2 := by
    exact_mod_cast hw
  have hℓ : (0 : ℝ) < ((Nat.lcm d e : ℕ) : ℝ) := by exact_mod_cast hl
  have hg : (0 : ℝ) < ((Nat.gcd d e : ℕ) : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left e hd
  set ℓ : ℝ := ((Nat.lcm d e : ℕ) : ℝ)
  set g : ℝ := ((Nat.gcd d e : ℕ) : ℝ)
  have hN : (0 : ℝ) ≤ N := by positivity
  have hq : g ^ 2 / ((d : ℝ) * e) = g / ℓ := by
    rw [← hgl]; field_simp
  rw [hq]
  have key : 2 * ℓ * |(T : ℝ)| ≤ 8 * ℓ ^ 2 + N * P := by
    have h1 : |2 * ℓ * (T : ℝ)| ≤ |2 * ℓ * T - N * P| + |(N : ℝ) * P| := by
      have := abs_add_le (2 * ℓ * (T : ℝ) - N * P) (N * P)
      simpa using this
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ℓ), abs_of_nonneg (mul_nonneg hN hP0)] at h1
    nlinarith
  have hNP : (N : ℝ) * P ≤ 2 * ℓ * (N * (g / ℓ)) := by
    rw [show 2 * ℓ * (N * (g / ℓ)) = N * (2 * g) by field_simp]
    exact mul_le_mul_of_nonneg_left hP2 hN
  have h8 : 8 * ℓ ^ 2 ≤ 2 * ℓ * (4 * (d * e)) := by nlinarith
  have := key.trans (add_le_add h8 hNP)
  rw [show 2 * ℓ * (4 * ((d : ℝ) * e)) + 2 * ℓ * (N * (g / ℓ)) =
    2 * ℓ * (N * (g / ℓ) + 4 * (d * e)) by ring] at this
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 2 * ℓ)

/-- **Elementary energy bound for binary signals** (any coefficients `|a_d| ≤ A`):
`∑_{n<N} (∑_{d ≤ R} a_d r_d(n))² ≤ A²·(N·∑_{d,e ≤ R} gcd(d,e)²/(de) + 4(∑_{d ≤ R} d)²)`. -/
theorem energy_le (R N : ℕ) (a : ℕ → ℝ) (A : ℝ) (ha : ∀ d ∈ Icc 1 R, |a d| ≤ A) :
    ∑ n ∈ range N, (∑ d ∈ Icc 1 R, a d * r d n) ^ 2 ≤
      A ^ 2 * (N * ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, (Nat.gcd d e : ℝ) ^ 2 / (d * e) +
        4 * (∑ d ∈ Icc 1 R, (d : ℝ)) ^ 2) := by
  have hexp : ∀ n, (∑ d ∈ Icc 1 R, a d * r d n) ^ 2 =
      ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, a d * a e * ((r d n * r e n : ℤ) : ℝ) := by
    intro n; rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    push_cast; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ d ∈ Icc 1 R, ∑ n ∈ range N, ∑ e ∈ Icc 1 R, a d * a e * ((r d n * r e n : ℤ) : ℝ) =
      ∑ e ∈ Icc 1 R, a d * a e * ((∑ n ∈ range N, r d n * r e n : ℤ) : ℝ) := by
    intro d _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hswap]
  have hterm : ∀ d ∈ Icc 1 R, ∀ e ∈ Icc 1 R,
      a d * a e * ((∑ n ∈ range N, r d n * r e n : ℤ) : ℝ) ≤
        A ^ 2 * (N * ((Nat.gcd d e : ℝ) ^ 2 / (d * e)) + 4 * ((d : ℝ) * e)) := by
    intro d hd e he
    have hd0 : 0 < d := (Finset.mem_Icc.1 hd).1
    have he0 : 0 < e := (Finset.mem_Icc.1 he).1
    have hb := pair_bound hd0 he0 N
    have had := ha d hd; have hae := ha e he
    have hA : 0 ≤ A := (abs_nonneg _).trans had
    calc a d * a e * ((∑ n ∈ range N, r d n * r e n : ℤ) : ℝ)
        ≤ |a d * a e * ((∑ n ∈ range N, r d n * r e n : ℤ) : ℝ)| := le_abs_self _
      _ = |a d| * |a e| * |((∑ n ∈ range N, r d n * r e n : ℤ) : ℝ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ A * A * (N * ((Nat.gcd d e : ℝ) ^ 2 / (d * e)) + 4 * ((d : ℝ) * e)) := by
          apply mul_le_mul (mul_le_mul had hae (abs_nonneg _) hA) hb (abs_nonneg _)
            (mul_nonneg hA hA)
      _ = _ := by ring
  calc _ ≤ ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
        A ^ 2 * (N * ((Nat.gcd d e : ℝ) ^ 2 / (d * e)) + 4 * ((d : ℝ) * e)) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hterm d hd e he
    _ = _ := by
      rw [sq (∑ d ∈ Icc 1 R, (d : ℝ)), Finset.sum_mul_sum]
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma inv_sum_multiples (k R : ℕ) (hk : 0 < k) :
    ∑ d ∈ (Icc 1 R).filter (fun d => k ∣ d), (k : ℝ) / d ≤ 1 + Real.log R := by
  have himg : (Icc 1 R).filter (fun d => k ∣ d) = (Icc 1 (R / k)).image (fun m => k * m) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, m, rfl⟩
      refine ⟨m, ⟨Nat.pos_of_ne_zero fun h => by simp [h] at h1, ?_⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le hk).2 (by rw [Nat.mul_comm]; exact h2)
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hk h1, ?_⟩, dvd_mul_right k m⟩
      have := (Nat.le_div_iff_mul_le hk).1 h2
      rw [Nat.mul_comm]; exact this
  rw [himg, Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hk h]
  have hterm : ∀ m ∈ Icc 1 (R / k), (k : ℝ) / ((k * m : ℕ) : ℝ) = (m : ℝ)⁻¹ := by
    intro m _
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast; field_simp
  rw [Finset.sum_congr rfl hterm]
  calc ∑ m ∈ Icc 1 (R / k), (m : ℝ)⁻¹ ≤ ∑ m ∈ Icc 1 R, (m : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self R k))
          fun m _ _ => by positivity
    _ = (harmonic R : ℝ) := by
        simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log R := harmonic_le_one_add_log R

/-- **Gram bound**: `∑_{d,e ≤ R} gcd(d,e)²/(de) ≤ R·(1 + log R)²`. -/
theorem gram_sum_le (R : ℕ) :
    ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, (Nat.gcd d e : ℝ) ^ 2 / (d * e) ≤ R * (1 + Real.log R) ^ 2 := by
  have hpt : ∀ d ∈ Icc 1 R, ∀ e ∈ Icc 1 R, (Nat.gcd d e : ℝ) ^ 2 / (d * e) ≤
      ∑ k ∈ Icc 1 R, (if k ∣ d then (k : ℝ) / d else 0) * (if k ∣ e then (k : ℝ) / e else 0) := by
    intro d hd e he
    have hd1 := (mem_Icc.1 hd).1
    have hg : Nat.gcd d e ∈ Icc 1 R := mem_Icc.2 ⟨Nat.gcd_pos_of_pos_left e hd1,
      (Nat.gcd_le_left e hd1).trans (mem_Icc.1 hd).2⟩
    rw [← Finset.sum_erase_add _ _ hg, if_pos (Nat.gcd_dvd_left d e), if_pos (Nat.gcd_dvd_right d e)]
    have h0 : 0 ≤ ∑ k ∈ (Icc 1 R).erase (Nat.gcd d e),
        (if k ∣ d then (k : ℝ) / d else 0) * (if k ∣ e then (k : ℝ) / e else 0) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (by split_ifs <;> positivity)
        (by split_ifs <;> positivity)
    have : (Nat.gcd d e : ℝ) ^ 2 / (d * e) = (Nat.gcd d e : ℝ) / d * ((Nat.gcd d e : ℝ) / e) := by
      ring
    linarith
  calc _ ≤ ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, ∑ k ∈ Icc 1 R,
        (if k ∣ d then (k : ℝ) / d else 0) * (if k ∣ e then (k : ℝ) / e else 0) :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hpt d hd e he
    _ = ∑ k ∈ Icc 1 R, (∑ d ∈ Icc 1 R, (if k ∣ d then (k : ℝ) / d else 0)) ^ 2 := by
        refine (Finset.sum_congr rfl fun d _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul_sum]
    _ ≤ ∑ k ∈ Icc 1 R, (1 + Real.log R) ^ 2 := Finset.sum_le_sum fun k hk => by
        rw [← Finset.sum_filter]
        have h := inv_sum_multiples k R (mem_Icc.1 hk).1
        have h0 : 0 ≤ ∑ d ∈ (Icc 1 R).filter (fun d => k ∣ d), (k : ℝ) / d :=
          Finset.sum_nonneg fun d _ => by positivity
        rw [sq, sq]; exact mul_self_le_mul_self h0 h
    _ = _ := by simp

section SmallSector
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- **Small-divisor sector, unconditional and elementary**:
`∑_{n<N} (∑_{d ≤ R} μ(d) log d · r_d(n))² ≤ log²R·(N·R(1+log R)² + 4(∑_{d≤R} d)²)`.
It uses only `|μ(d) log d| ≤ log R`; no cancellation of `μ` enters. -/
theorem small_sector (R N : ℕ) :
    ∑ n ∈ range N, (∑ d ∈ Icc 1 R, (μ d : ℝ) * Real.log d * r d n) ^ 2 ≤
      Real.log R ^ 2 * (N * (R * (1 + Real.log R) ^ 2) + 4 * (∑ d ∈ Icc 1 R, (d : ℝ)) ^ 2) := by
  have hb : ∀ d ∈ Icc 1 R, |(μ d : ℝ) * Real.log d| ≤ Real.log R := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.1 hd).1
    have hdR : (d : ℝ) ≤ R := by exact_mod_cast (mem_Icc.1 hd).2
    have hl0 : 0 ≤ Real.log d := Real.log_nonneg hd1
    have hlR : Real.log d ≤ Real.log R := Real.log_le_log (by linarith) hdR
    have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    rw [abs_mul, abs_of_nonneg hl0]
    calc |(μ d : ℝ)| * Real.log d ≤ 1 * Real.log d := mul_le_mul_of_nonneg_right hm hl0
      _ ≤ Real.log R := by linarith
  have h := energy_le R N (fun d => (μ d : ℝ) * Real.log d) (Real.log R) hb
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hN : (0 : ℝ) ≤ N := by positivity
  linarith [mul_le_mul_of_nonneg_left (gram_sum_le R) hN]

end SmallSector

end VortexIdeas.MobiusResonanceV1

#print axioms VortexIdeas.MobiusResonanceV1.resonance
#print axioms VortexIdeas.MobiusResonanceV1.B_moebius
#print axioms VortexIdeas.MobiusResonanceV1.H_eq
#print axioms VortexIdeas.MobiusResonanceV1.energy_le
#print axioms VortexIdeas.MobiusResonanceV1.gram_sum_le
#print axioms VortexIdeas.MobiusResonanceV1.small_sector

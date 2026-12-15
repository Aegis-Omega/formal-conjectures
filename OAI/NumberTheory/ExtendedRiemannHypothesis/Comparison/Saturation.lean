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
/- This file was copied from openai/math (lean/OAI) and was modified. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Cost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Aperture
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitIndex

/-!
# Standalone saturation predicate

See Definition "Full digit circuit" (a:full). Here kept independent
of low signals; just specify the view where we count read cost.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes NumberField

/-- Standalone saturation of the read of the observable `o` reduced
modulo the digit prime. Use the joint (all lanes) normalized read cost.
We do a **single read in the product group**, sharing the whole vector;
this gives tuples of shares exactly as in separate reads and with
additive baseline. -/
def Saturation {K : Type} [Field K] [NumberField K] {E : Type} [Finite E]
    (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)) (C : ℕ)
    {sa : ScaleParams} {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    (V : View Plane E) {n : ℕ} (o : Fin n → E → 𝓞 K) : Prop :=
  n * (d.τ * apertureMass * Real.log Q.q - C / d.R) ≤
    J.readCost V (fun e i => Q.res (o i e)) (F.scale d.τ)

lemma Saturation.mono {K : Type} [Field K] [NumberField K] {E : Type} [Finite E]
    {Q : DigitPrime K} {J : ColdPrice (ZMod Q.q)} {C C' : ℕ}
    {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}
    {V : View Plane E} {n : ℕ} {o : Fin n → E → 𝓞 K}
    (h : Saturation Q J C d F V o) (hC : C ≤ C') :
    Saturation Q J C' d F V o := by
  unfold Saturation at *
  have := d.R_pos
  exact le_trans (by gcongr) h

end OAI.NumberTheory.ExtendedRiemannHypothesis

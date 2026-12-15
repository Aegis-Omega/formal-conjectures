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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Defs

/-!
# Pressure of a Bose system

Coefficients, scores, and pressure (definitions). The user-facing `press` evaluates
a Bose system under a pricing, using a specified scale and optionally a formal-series
weight.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X : Type} [CommRing R] [Field K] (T : Bose R L X)

/-- Score at given degrees: summed intercepts (negative on rows),
divided by scale `t` to get physical units. -/
def score (t : ℝ) : Deg X T.I →+ ℝ where
  toFun d :=
    (d.2.sum (fun i n => (n : ℝ) * (T.loc i).b) -
      d.1.sum (fun x n => (n : ℝ) * (T.row x).b)) / t
  map_zero' := by simp
  map_add' d e := by
    rw [Prod.fst_add, Prod.snd_add, Finsupp.sum_add_index', Finsupp.sum_add_index']
    · rw [← add_div]
      congr 1; abel
    all_goals simp [add_mul]

/-- Product of powers requested at taps. -/
def powers (d : T.I →₀ ℕ) : Signal R L X :=
  d.prod fun i n => T.tap i ^ n

/-- The underlying graded array, over the system's coefficient ring. -/
def graded (t : ℝ) (w : BoseWeight R L X) : Graded R L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff l d := MvPowerSeries.coeff d.1 (w l * ↑(T.powers d.2 l))

/-- Pressure of a Bose system at pricing `P`, scale `t` (normally positive),
and weight `w` (by default the constant 1). -/
def press [Finite L] [Finite X] (P : Pricing R K) (t : ℝ)
    (w : BoseWeight K L X := 1) : EReal :=
  ((T.map P.map).graded t w).pressure P.price

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

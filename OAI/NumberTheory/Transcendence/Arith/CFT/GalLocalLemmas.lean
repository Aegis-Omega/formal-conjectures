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

public import OAI.NumberTheory.Transcendence.Arith.CFT.GalLocal
public import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob

/-!
# Galois character finite local API

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith.CFT.Char

open Local

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)

lemma atPrime_eq_one_iff (v : FinPlace K) : χ.atPrime v = 1 ↔ χ.Split v := by
  refine ⟨fun h => ?_, fun h => h.atPrime_eq_one⟩
  have hu := (χ.atPrime_ne_zero_iff v).mp (h ▸ one_ne_zero)
  rw [atPrime, ite_eq_left hu] at h
  exact (arithFrobAt_spec K (pointAt v)).decompAt_le
    (χ.ker.isClosed_of_isOpen χ.isOpen_ker) hu
    (χ.ker.inv_mem h)

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

lemma split_finPlace : χ.Split (finPlace K ι) ↔ decompAt K ι ≤ χ.ker :=
  decompGroup_le_normal ..

lemma isUnramified_finPlace : χ.IsUnramified (finPlace K ι) ↔ inertiaAt K ι ≤ χ.ker :=
  inertiaGroup_le_normal ..

variable {χ ι}

lemma IsUnramified.atPrime_eq (hu : χ.IsUnramified (finPlace K ι))
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    χ.atPrime (finPlace K ι) = χ g := by
  rw [atPrime, ite_eq_left hu]
  obtain ⟨σ,hσ⟩ := conjFrob_pointAt K ι
  have hg' := (hσ.arith g).mp hg
  have h := (arithFrobAt_spec K (pointAt (finPlace K ι)))
  have d := hu ((h.iff_inv_mul_mem _).mp hg')
  rw [← ker_toUnits, MonoidHom.mem_ker, inv_inv, map_mul, map_inv,
    mul_inv_eq_one, MulAut.conj_apply, map_mul, map_mul, map_inv,
    mul_comm (χ.toUnits σ), mul_inv_cancel_right] at d
  exact congrArg Units.val d

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence

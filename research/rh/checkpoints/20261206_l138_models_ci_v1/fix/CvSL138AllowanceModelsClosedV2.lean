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

import CvSL138ModelNearSum000V1
import CvSL138ModelNearSum032V1
import CvSL138ModelNearSum064V1
import CvSL138ModelNearSum096V1
import CvSL138ModelNearSum128V1
import CvSL138ModelNearSum160V1
import CvSL138ModelNearSum192V1
import CvSL138ModelNearSum224V1
import CvSL138ModelNearSum256V1
import CvSL138ModelNearSum288V1
import CvSL138ModelNearSum320V1
import CvSL138ModelNearSum352V1
import CvSL138ModelNearSum384V1
import CvSL138ModelNearSum416V1
import CvSL138ModelNearSum448V1
import CvSL138ModelNearSum480V1
import CvSL138ModelNearSum512V1
import CvSL138ModelNearSum544V1
import CvSL138ModelNearSum576V1
import CvSL138ModelNearSum608V1
import CvSL138ModelNearSum640V1
import CvSL138ModelNearSum672V1
import CvSL138ModelNearSum704V1
import CvSL138ModelFarSum000V1
import CvSL138ModelFarSum032V1
import CvSL138ModelFarSum064V1
import CvSL138ModelFarSum096V1
import CvSL138ModelFarSum128V1
import CvSL138ModelFarSum160V1
import CvSL138ModelFarSum192V1
import CvSL138ModelFarSum224V1
import CvSL138ModelFarSum256V1
import CvSL138ModelFarSum288V1
import CvSL138ModelFarSum320V1
import CvSL138ModelFarSum352V1
import CvSL138ModelFarSum384V1
import CvSL138ModelFarSum416V1
import CvSL138ModelFarSum448V1
import CvSL138ModelFarSum480V1
import CvSL138ModelFarSum512V1
import CvSL138ModelFarSum544V1
import CvSL138ModelFarSum576V1
import CvSL138ModelFarSum608V1
import CvSL138ModelFarSum640V1
import CvSL138ModelFarSum672V1
import CvSL138ModelFarSum704V1
open Finset
open AEGIS.CvSL138FixedPointV1 AEGIS.CvSL138AllowanceBlocksV1
open AEGIS.CvSL138ModelRowsV1
open AEGIS.CvSL138AllowancePartsV1 AEGIS.CvSL138AllowanceEvalV1
open AEGIS.CvSL138CentreEvalV1
open AEGIS.CvSL138AllowanceNearDenomV1 (denomData_eq)
open AEGIS.CvSL138AllowanceNumeralsV1 (values)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open AEGIS.CvSL138ModelSumsV1
namespace AEGIS.CvSL138ModelSumsV2

theorem near_sum_cached : Iv.sum univ nearRow = values.nearModelSquares := by
  rw [← sumBlocks_all nearRow [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 15] (by decide)]
  simp only [sumBlocks, Nat.reduceAdd, near_0, near_32, near_64, near_96, near_128, near_160, near_192, near_224, near_256, near_288, near_320, near_352, near_384, near_416, near_448, near_480, near_512, near_544, near_576, near_608, near_640, near_672, near_704]
  decide +kernel

theorem far_sum_cached : Iv.sum univ farRow = values.farModelSquares := by
  rw [← sumBlocks_all farRow [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 15] (by decide)]
  simp only [sumBlocks, Nat.reduceAdd, far_0, far_32, far_64, far_96, far_128, far_160, far_192, far_224, far_256, far_288, far_320, far_352, far_384, far_416, far_448, far_480, far_512, far_544, far_576, far_608, far_640, far_672, far_704]
  decide +kernel

theorem nearModelSum_eq : nearModelSum normNearIv nearDenomIv = values.nearModelSquares := by
  have h1 : nearCached = nearNumerIv := funext nearCached_eq
  have h2 : AEGIS.CvSL138AllowanceNearDenomV1.denomData = nearDenomIv := funext denomData_eq
  have h : nearModelSum normNearIv nearDenomIv = Iv.sum univ nearRow := by
    unfold nearRow
    rw [h1, h2]
    rfl
  exact h.trans near_sum_cached

theorem farModelSum_eq : farModelSum farBaseIv = values.farModelSquares := by
  have h : farModelSum farBaseIv = Iv.sum univ farRow := by
    unfold farRow
    rw [farCached_eq]
    rfl
  exact h.trans far_sum_cached

theorem allowance_ok : checkAllowance = true :=
  AEGIS.CvSL138AllowanceNearClosedV1.allowance_ok_of_models nearModelSum_eq farModelSum_eq

end AEGIS.CvSL138ModelSumsV2

#print axioms AEGIS.CvSL138ModelSumsV2.nearModelSum_eq
#print axioms AEGIS.CvSL138ModelSumsV2.farModelSum_eq
#print axioms AEGIS.CvSL138ModelSumsV2.allowance_ok

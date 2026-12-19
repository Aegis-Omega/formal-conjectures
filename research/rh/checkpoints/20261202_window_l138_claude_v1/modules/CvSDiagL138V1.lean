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
import CvSDiagL138D0V1
import CvSDiagL138D10V1
import CvSDiagL138D13V1
import CvSDiagL138D16V1
import CvSDiagL138D19V1
import CvSDiagL138D22V1
import CvSDiagL138D25V1
import CvSDiagL138D28V1
import CvSDiagL138D31V1
import CvSDiagL138D34V1
import CvSDiagL138D37V1
import CvSDiagL138D40V1
import CvSDiagL138D43V1
import CvSDiagL138D46V1
import CvSDiagL138D49V1
import CvSDiagL138D52V1
import CvSDiagL138D55V1
import CvSDiagL138D58V1
import CvSDiagL138D61V1
import CvSDiagL138D64V1
import CvSDiagL138D67V1
import CvSDiagL138D70V1
import CvSDiagL138D73V1
import CvSDiagL138D76V1
import CvSDiagL138D79V1
import CvSDiagL138D82V1
import CvSDiagL138D85V1
import CvSDiagL138D88V1
import CvSDiagL138D91V1
import CvSDiagL138D94V1
import CvSDiagL138D97V1
import CvSDiagL138D100V1
import CvSDiagL138D103V1
import CvSDiagL138D106V1
import CvSDiagL138D109V1
import CvSDiagL138D112V1
import CvSDiagL138D115V1
import CvSDiagL138D118V1
import CvSDiagL138D121V1
import CvSDiagL138D124V1
import CvSDiagL138D127V1
import CvSDiagL138D130V1
import CvSDiagL138D133V1
import CvSDiagL138D136V1
import CvSDiagL138D139V1
import CvSDiagL138D142V1
import CvSDiagL138D145V1
import CvSDiagL138D148V1
import CvSDiagL138D151V1
import CvSDiagL138D154V1
import CvSDiagL138D157V1
import CvSDiagL138D160V1
import CvSDiagL138D163V1
import CvSDiagL138D166V1
import CvSDiagL138D169V1
import CvSDiagL138D172V1
import CvSDiagL138D175V1
import CvSDiagL138D178V1
import CvSDiagL138D181V1
import CvSDiagL138D184V1
import CvSDiagL138D187V1
import CvSDiagL138D190V1
import CvSDiagL138D193V1
import CvSDiagL138D196V1
import CvSDiagL138D199V1
import CvSDiagL138D202V1
import CvSDiagL138D205V1
import CvSDiagL138D208V1
import CvSDiagL138D211V1
import CvSDiagL138D214V1
import CvSDiagL138D217V1
import CvSDiagL138D220V1
import CvSDiagL138D223V1
import CvSDiagL138D226V1
import CvSDiagL138D229V1
import CvSDiagL138D232V1
import CvSDiagL138D235V1
import CvSDiagL138D238V1
import CvSDiagL138D241V1
import CvSDiagL138D244V1
import CvSDiagL138D247V1
import CvSDiagL138D250V1
import CvSDiagL138D253V1
import CvSDiagL138D256V1
import CvSDiagL138D259V1
import CvSDiagL138D262V1
import CvSDiagL138D265V1
import CvSDiagL138D268V1
import CvSDiagL138D271V1
import CvSDiagL138D274V1
import CvSDiagL138D277V1
import CvSDiagL138D280V1
import CvSDiagL138D283V1
import CvSDiagL138D286V1
import CvSDiagL138D289V1
import CvSDiagL138D292V1
import CvSDiagL138D295V1
import CvSDiagL138D298V1
import CvSDiagL138D301V1
import CvSDiagL138D304V1
import CvSDiagL138D307V1
import CvSDiagL138D310V1
import CvSDiagL138D313V1
import CvSDiagL138D316V1
import CvSDiagL138D319V1
import CvSDiagL138D322V1
import CvSDiagL138D325V1
import CvSDiagL138D328V1
import CvSDiagL138D331V1
import CvSDiagL138D334V1
import CvSDiagL138D337V1
import CvSDiagL138D340V1
import CvSDiagL138D343V1
import CvSDiagL138D346V1
import CvSDiagL138D349V1
import CvSDiagL138D352V1
import CvSDiagL138D355V1
import CvSDiagL138D358V1

/-!
# The 13/8 diagonal `cvsEntry M (13/8) n n` in the v2 boxes, `|n| ≤ 360`

`diag_check_all`: the 361 checks of the chunk modules. `diag_mem_v2`: for every prime cutoff `M ≥ 5` and
`|n| ≤ 360`, `cvsEntry M (13/8) n n ∈ [dLo |n|, dHi |n|]`, the v2 generator boxes (`CvSDiagL138DataV1`);
`n ≤ −1` by `cvsEntry_diag_neg`. Not RH.
-/

open Finset

namespace AEGIS.CvSDiagL138V1

open AEGIS.CvSDiagL138DataV1 AEGIS.CvSDiagL138CoreV1 AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSArchDiagV1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem diag_check_all {n : ℕ} (h : n ≤ 360) : diagCheck n (dLo n) (dHi n) = true := by
  by_cases h0 : n < 10
  · have l0 : 0 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D0V1.c0 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D0V1.c1 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D0V1.c2 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D0V1.c3 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D0V1.c4 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D0V1.c5 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D0V1.c6 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D0V1.c7 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D0V1.c8 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D0V1.c9 (by norm_num) (by norm_num)
  by_cases h10 : n < 13
  · have l10 : 10 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D10V1.c10 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D10V1.c11 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D10V1.c12 (by norm_num) (by norm_num)
  by_cases h13 : n < 16
  · have l13 : 13 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D13V1.c13 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D13V1.c14 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D13V1.c15 (by norm_num) (by norm_num)
  by_cases h16 : n < 19
  · have l16 : 16 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D16V1.c16 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D16V1.c17 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D16V1.c18 (by norm_num) (by norm_num)
  by_cases h19 : n < 22
  · have l19 : 19 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D19V1.c19 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D19V1.c20 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D19V1.c21 (by norm_num) (by norm_num)
  by_cases h22 : n < 25
  · have l22 : 22 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D22V1.c22 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D22V1.c23 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D22V1.c24 (by norm_num) (by norm_num)
  by_cases h25 : n < 28
  · have l25 : 25 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D25V1.c25 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D25V1.c26 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D25V1.c27 (by norm_num) (by norm_num)
  by_cases h28 : n < 31
  · have l28 : 28 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D28V1.c28 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D28V1.c29 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D28V1.c30 (by norm_num) (by norm_num)
  by_cases h31 : n < 34
  · have l31 : 31 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D31V1.c31 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D31V1.c32 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D31V1.c33 (by norm_num) (by norm_num)
  by_cases h34 : n < 37
  · have l34 : 34 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D34V1.c34 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D34V1.c35 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D34V1.c36 (by norm_num) (by norm_num)
  by_cases h37 : n < 40
  · have l37 : 37 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D37V1.c37 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D37V1.c38 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D37V1.c39 (by norm_num) (by norm_num)
  by_cases h40 : n < 43
  · have l40 : 40 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D40V1.c40 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D40V1.c41 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D40V1.c42 (by norm_num) (by norm_num)
  by_cases h43 : n < 46
  · have l43 : 43 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D43V1.c43 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D43V1.c44 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D43V1.c45 (by norm_num) (by norm_num)
  by_cases h46 : n < 49
  · have l46 : 46 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D46V1.c46 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D46V1.c47 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D46V1.c48 (by norm_num) (by norm_num)
  by_cases h49 : n < 52
  · have l49 : 49 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D49V1.c49 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D49V1.c50 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D49V1.c51 (by norm_num) (by norm_num)
  by_cases h52 : n < 55
  · have l52 : 52 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D52V1.c52 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D52V1.c53 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D52V1.c54 (by norm_num) (by norm_num)
  by_cases h55 : n < 58
  · have l55 : 55 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D55V1.c55 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D55V1.c56 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D55V1.c57 (by norm_num) (by norm_num)
  by_cases h58 : n < 61
  · have l58 : 58 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D58V1.c58 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D58V1.c59 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D58V1.c60 (by norm_num) (by norm_num)
  by_cases h61 : n < 64
  · have l61 : 61 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D61V1.c61 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D61V1.c62 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D61V1.c63 (by norm_num) (by norm_num)
  by_cases h64 : n < 67
  · have l64 : 64 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D64V1.c64 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D64V1.c65 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D64V1.c66 (by norm_num) (by norm_num)
  by_cases h67 : n < 70
  · have l67 : 67 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D67V1.c67 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D67V1.c68 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D67V1.c69 (by norm_num) (by norm_num)
  by_cases h70 : n < 73
  · have l70 : 70 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D70V1.c70 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D70V1.c71 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D70V1.c72 (by norm_num) (by norm_num)
  by_cases h73 : n < 76
  · have l73 : 73 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D73V1.c73 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D73V1.c74 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D73V1.c75 (by norm_num) (by norm_num)
  by_cases h76 : n < 79
  · have l76 : 76 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D76V1.c76 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D76V1.c77 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D76V1.c78 (by norm_num) (by norm_num)
  by_cases h79 : n < 82
  · have l79 : 79 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D79V1.c79 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D79V1.c80 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D79V1.c81 (by norm_num) (by norm_num)
  by_cases h82 : n < 85
  · have l82 : 82 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D82V1.c82 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D82V1.c83 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D82V1.c84 (by norm_num) (by norm_num)
  by_cases h85 : n < 88
  · have l85 : 85 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D85V1.c85 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D85V1.c86 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D85V1.c87 (by norm_num) (by norm_num)
  by_cases h88 : n < 91
  · have l88 : 88 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D88V1.c88 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D88V1.c89 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D88V1.c90 (by norm_num) (by norm_num)
  by_cases h91 : n < 94
  · have l91 : 91 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D91V1.c91 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D91V1.c92 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D91V1.c93 (by norm_num) (by norm_num)
  by_cases h94 : n < 97
  · have l94 : 94 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D94V1.c94 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D94V1.c95 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D94V1.c96 (by norm_num) (by norm_num)
  by_cases h97 : n < 100
  · have l97 : 97 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D97V1.c97 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D97V1.c98 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D97V1.c99 (by norm_num) (by norm_num)
  by_cases h100 : n < 103
  · have l100 : 100 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D100V1.c100 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D100V1.c101 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D100V1.c102 (by norm_num) (by norm_num)
  by_cases h103 : n < 106
  · have l103 : 103 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D103V1.c103 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D103V1.c104 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D103V1.c105 (by norm_num) (by norm_num)
  by_cases h106 : n < 109
  · have l106 : 106 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D106V1.c106 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D106V1.c107 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D106V1.c108 (by norm_num) (by norm_num)
  by_cases h109 : n < 112
  · have l109 : 109 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D109V1.c109 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D109V1.c110 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D109V1.c111 (by norm_num) (by norm_num)
  by_cases h112 : n < 115
  · have l112 : 112 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D112V1.c112 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D112V1.c113 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D112V1.c114 (by norm_num) (by norm_num)
  by_cases h115 : n < 118
  · have l115 : 115 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D115V1.c115 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D115V1.c116 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D115V1.c117 (by norm_num) (by norm_num)
  by_cases h118 : n < 121
  · have l118 : 118 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D118V1.c118 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D118V1.c119 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D118V1.c120 (by norm_num) (by norm_num)
  by_cases h121 : n < 124
  · have l121 : 121 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D121V1.c121 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D121V1.c122 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D121V1.c123 (by norm_num) (by norm_num)
  by_cases h124 : n < 127
  · have l124 : 124 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D124V1.c124 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D124V1.c125 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D124V1.c126 (by norm_num) (by norm_num)
  by_cases h127 : n < 130
  · have l127 : 127 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D127V1.c127 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D127V1.c128 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D127V1.c129 (by norm_num) (by norm_num)
  by_cases h130 : n < 133
  · have l130 : 130 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D130V1.c130 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D130V1.c131 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D130V1.c132 (by norm_num) (by norm_num)
  by_cases h133 : n < 136
  · have l133 : 133 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D133V1.c133 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D133V1.c134 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D133V1.c135 (by norm_num) (by norm_num)
  by_cases h136 : n < 139
  · have l136 : 136 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D136V1.c136 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D136V1.c137 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D136V1.c138 (by norm_num) (by norm_num)
  by_cases h139 : n < 142
  · have l139 : 139 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D139V1.c139 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D139V1.c140 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D139V1.c141 (by norm_num) (by norm_num)
  by_cases h142 : n < 145
  · have l142 : 142 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D142V1.c142 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D142V1.c143 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D142V1.c144 (by norm_num) (by norm_num)
  by_cases h145 : n < 148
  · have l145 : 145 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D145V1.c145 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D145V1.c146 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D145V1.c147 (by norm_num) (by norm_num)
  by_cases h148 : n < 151
  · have l148 : 148 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D148V1.c148 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D148V1.c149 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D148V1.c150 (by norm_num) (by norm_num)
  by_cases h151 : n < 154
  · have l151 : 151 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D151V1.c151 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D151V1.c152 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D151V1.c153 (by norm_num) (by norm_num)
  by_cases h154 : n < 157
  · have l154 : 154 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D154V1.c154 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D154V1.c155 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D154V1.c156 (by norm_num) (by norm_num)
  by_cases h157 : n < 160
  · have l157 : 157 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D157V1.c157 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D157V1.c158 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D157V1.c159 (by norm_num) (by norm_num)
  by_cases h160 : n < 163
  · have l160 : 160 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D160V1.c160 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D160V1.c161 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D160V1.c162 (by norm_num) (by norm_num)
  by_cases h163 : n < 166
  · have l163 : 163 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D163V1.c163 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D163V1.c164 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D163V1.c165 (by norm_num) (by norm_num)
  by_cases h166 : n < 169
  · have l166 : 166 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D166V1.c166 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D166V1.c167 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D166V1.c168 (by norm_num) (by norm_num)
  by_cases h169 : n < 172
  · have l169 : 169 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D169V1.c169 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D169V1.c170 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D169V1.c171 (by norm_num) (by norm_num)
  by_cases h172 : n < 175
  · have l172 : 172 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D172V1.c172 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D172V1.c173 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D172V1.c174 (by norm_num) (by norm_num)
  by_cases h175 : n < 178
  · have l175 : 175 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D175V1.c175 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D175V1.c176 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D175V1.c177 (by norm_num) (by norm_num)
  by_cases h178 : n < 181
  · have l178 : 178 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D178V1.c178 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D178V1.c179 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D178V1.c180 (by norm_num) (by norm_num)
  by_cases h181 : n < 184
  · have l181 : 181 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D181V1.c181 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D181V1.c182 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D181V1.c183 (by norm_num) (by norm_num)
  by_cases h184 : n < 187
  · have l184 : 184 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D184V1.c184 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D184V1.c185 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D184V1.c186 (by norm_num) (by norm_num)
  by_cases h187 : n < 190
  · have l187 : 187 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D187V1.c187 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D187V1.c188 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D187V1.c189 (by norm_num) (by norm_num)
  by_cases h190 : n < 193
  · have l190 : 190 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D190V1.c190 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D190V1.c191 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D190V1.c192 (by norm_num) (by norm_num)
  by_cases h193 : n < 196
  · have l193 : 193 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D193V1.c193 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D193V1.c194 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D193V1.c195 (by norm_num) (by norm_num)
  by_cases h196 : n < 199
  · have l196 : 196 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D196V1.c196 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D196V1.c197 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D196V1.c198 (by norm_num) (by norm_num)
  by_cases h199 : n < 202
  · have l199 : 199 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D199V1.c199 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D199V1.c200 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D199V1.c201 (by norm_num) (by norm_num)
  by_cases h202 : n < 205
  · have l202 : 202 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D202V1.c202 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D202V1.c203 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D202V1.c204 (by norm_num) (by norm_num)
  by_cases h205 : n < 208
  · have l205 : 205 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D205V1.c205 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D205V1.c206 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D205V1.c207 (by norm_num) (by norm_num)
  by_cases h208 : n < 211
  · have l208 : 208 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D208V1.c208 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D208V1.c209 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D208V1.c210 (by norm_num) (by norm_num)
  by_cases h211 : n < 214
  · have l211 : 211 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D211V1.c211 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D211V1.c212 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D211V1.c213 (by norm_num) (by norm_num)
  by_cases h214 : n < 217
  · have l214 : 214 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D214V1.c214 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D214V1.c215 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D214V1.c216 (by norm_num) (by norm_num)
  by_cases h217 : n < 220
  · have l217 : 217 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D217V1.c217 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D217V1.c218 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D217V1.c219 (by norm_num) (by norm_num)
  by_cases h220 : n < 223
  · have l220 : 220 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D220V1.c220 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D220V1.c221 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D220V1.c222 (by norm_num) (by norm_num)
  by_cases h223 : n < 226
  · have l223 : 223 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D223V1.c223 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D223V1.c224 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D223V1.c225 (by norm_num) (by norm_num)
  by_cases h226 : n < 229
  · have l226 : 226 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D226V1.c226 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D226V1.c227 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D226V1.c228 (by norm_num) (by norm_num)
  by_cases h229 : n < 232
  · have l229 : 229 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D229V1.c229 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D229V1.c230 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D229V1.c231 (by norm_num) (by norm_num)
  by_cases h232 : n < 235
  · have l232 : 232 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D232V1.c232 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D232V1.c233 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D232V1.c234 (by norm_num) (by norm_num)
  by_cases h235 : n < 238
  · have l235 : 235 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D235V1.c235 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D235V1.c236 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D235V1.c237 (by norm_num) (by norm_num)
  by_cases h238 : n < 241
  · have l238 : 238 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D238V1.c238 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D238V1.c239 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D238V1.c240 (by norm_num) (by norm_num)
  by_cases h241 : n < 244
  · have l241 : 241 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D241V1.c241 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D241V1.c242 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D241V1.c243 (by norm_num) (by norm_num)
  by_cases h244 : n < 247
  · have l244 : 244 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D244V1.c244 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D244V1.c245 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D244V1.c246 (by norm_num) (by norm_num)
  by_cases h247 : n < 250
  · have l247 : 247 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D247V1.c247 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D247V1.c248 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D247V1.c249 (by norm_num) (by norm_num)
  by_cases h250 : n < 253
  · have l250 : 250 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D250V1.c250 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D250V1.c251 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D250V1.c252 (by norm_num) (by norm_num)
  by_cases h253 : n < 256
  · have l253 : 253 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D253V1.c253 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D253V1.c254 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D253V1.c255 (by norm_num) (by norm_num)
  by_cases h256 : n < 259
  · have l256 : 256 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D256V1.c256 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D256V1.c257 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D256V1.c258 (by norm_num) (by norm_num)
  by_cases h259 : n < 262
  · have l259 : 259 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D259V1.c259 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D259V1.c260 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D259V1.c261 (by norm_num) (by norm_num)
  by_cases h262 : n < 265
  · have l262 : 262 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D262V1.c262 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D262V1.c263 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D262V1.c264 (by norm_num) (by norm_num)
  by_cases h265 : n < 268
  · have l265 : 265 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D265V1.c265 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D265V1.c266 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D265V1.c267 (by norm_num) (by norm_num)
  by_cases h268 : n < 271
  · have l268 : 268 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D268V1.c268 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D268V1.c269 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D268V1.c270 (by norm_num) (by norm_num)
  by_cases h271 : n < 274
  · have l271 : 271 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D271V1.c271 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D271V1.c272 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D271V1.c273 (by norm_num) (by norm_num)
  by_cases h274 : n < 277
  · have l274 : 274 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D274V1.c274 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D274V1.c275 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D274V1.c276 (by norm_num) (by norm_num)
  by_cases h277 : n < 280
  · have l277 : 277 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D277V1.c277 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D277V1.c278 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D277V1.c279 (by norm_num) (by norm_num)
  by_cases h280 : n < 283
  · have l280 : 280 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D280V1.c280 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D280V1.c281 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D280V1.c282 (by norm_num) (by norm_num)
  by_cases h283 : n < 286
  · have l283 : 283 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D283V1.c283 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D283V1.c284 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D283V1.c285 (by norm_num) (by norm_num)
  by_cases h286 : n < 289
  · have l286 : 286 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D286V1.c286 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D286V1.c287 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D286V1.c288 (by norm_num) (by norm_num)
  by_cases h289 : n < 292
  · have l289 : 289 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D289V1.c289 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D289V1.c290 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D289V1.c291 (by norm_num) (by norm_num)
  by_cases h292 : n < 295
  · have l292 : 292 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D292V1.c292 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D292V1.c293 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D292V1.c294 (by norm_num) (by norm_num)
  by_cases h295 : n < 298
  · have l295 : 295 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D295V1.c295 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D295V1.c296 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D295V1.c297 (by norm_num) (by norm_num)
  by_cases h298 : n < 301
  · have l298 : 298 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D298V1.c298 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D298V1.c299 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D298V1.c300 (by norm_num) (by norm_num)
  by_cases h301 : n < 304
  · have l301 : 301 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D301V1.c301 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D301V1.c302 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D301V1.c303 (by norm_num) (by norm_num)
  by_cases h304 : n < 307
  · have l304 : 304 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D304V1.c304 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D304V1.c305 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D304V1.c306 (by norm_num) (by norm_num)
  by_cases h307 : n < 310
  · have l307 : 307 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D307V1.c307 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D307V1.c308 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D307V1.c309 (by norm_num) (by norm_num)
  by_cases h310 : n < 313
  · have l310 : 310 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D310V1.c310 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D310V1.c311 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D310V1.c312 (by norm_num) (by norm_num)
  by_cases h313 : n < 316
  · have l313 : 313 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D313V1.c313 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D313V1.c314 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D313V1.c315 (by norm_num) (by norm_num)
  by_cases h316 : n < 319
  · have l316 : 316 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D316V1.c316 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D316V1.c317 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D316V1.c318 (by norm_num) (by norm_num)
  by_cases h319 : n < 322
  · have l319 : 319 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D319V1.c319 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D319V1.c320 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D319V1.c321 (by norm_num) (by norm_num)
  by_cases h322 : n < 325
  · have l322 : 322 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D322V1.c322 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D322V1.c323 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D322V1.c324 (by norm_num) (by norm_num)
  by_cases h325 : n < 328
  · have l325 : 325 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D325V1.c325 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D325V1.c326 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D325V1.c327 (by norm_num) (by norm_num)
  by_cases h328 : n < 331
  · have l328 : 328 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D328V1.c328 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D328V1.c329 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D328V1.c330 (by norm_num) (by norm_num)
  by_cases h331 : n < 334
  · have l331 : 331 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D331V1.c331 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D331V1.c332 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D331V1.c333 (by norm_num) (by norm_num)
  by_cases h334 : n < 337
  · have l334 : 334 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D334V1.c334 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D334V1.c335 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D334V1.c336 (by norm_num) (by norm_num)
  by_cases h337 : n < 340
  · have l337 : 337 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D337V1.c337 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D337V1.c338 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D337V1.c339 (by norm_num) (by norm_num)
  by_cases h340 : n < 343
  · have l340 : 340 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D340V1.c340 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D340V1.c341 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D340V1.c342 (by norm_num) (by norm_num)
  by_cases h343 : n < 346
  · have l343 : 343 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D343V1.c343 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D343V1.c344 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D343V1.c345 (by norm_num) (by norm_num)
  by_cases h346 : n < 349
  · have l346 : 346 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D346V1.c346 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D346V1.c347 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D346V1.c348 (by norm_num) (by norm_num)
  by_cases h349 : n < 352
  · have l349 : 349 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D349V1.c349 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D349V1.c350 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D349V1.c351 (by norm_num) (by norm_num)
  by_cases h352 : n < 355
  · have l352 : 352 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D352V1.c352 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D352V1.c353 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D352V1.c354 (by norm_num) (by norm_num)
  by_cases h355 : n < 358
  · have l355 : 355 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D355V1.c355 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D355V1.c356 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D355V1.c357 (by norm_num) (by norm_num)
  by_cases h358 : n < 361
  · have l358 : 358 ≤ n := by omega
    interval_cases n
    · exact mem_of_chk AEGIS.CvSDiagL138D358V1.c358 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D358V1.c359 (by norm_num) (by norm_num)
    · exact mem_of_chk AEGIS.CvSDiagL138D358V1.c360 (by norm_num) (by norm_num)
  omega

theorem Dser_neg (r : ℝ) : AEGIS.CvSDiagL138ZeroSampleV1.Dser (-r) = AEGIS.CvSDiagL138ZeroSampleV1.Dser r := by
  simp only [AEGIS.CvSDiagL138ZeroSampleV1.Dser, neg_sq]

/-- The diagonal is even in `n`. -/
theorem cvsEntry_diag_neg {M : ℕ} (hM : 5 ≤ M) (n : ℤ) :
    cvsEntry M (13 / 8) (-n) (-n) = cvsEntry M (13 / 8) n n := by
  rw [cvsEntry_diag_eq hM, cvsEntry_diag_eq hM]
  have e : 2 * Real.pi * ((-n : ℤ) : ℝ) / (13 / 8) = -(2 * Real.pi * (n : ℝ) / (13 / 8)) := by
    push_cast; ring
  rw [e, hplus_neg, Dser_neg]
  simp only [neg_mul, Real.cos_neg]

/-- **The v2 diagonal boxes**, `|n| ≤ 360`, every prime cutoff `M ≥ 5`. -/
theorem diag_mem_v2 {M : ℕ} (hM : 5 ≤ M) {n : ℤ} (hn : n.natAbs ≤ 360) :
    (dLo n.natAbs : ℝ) ≤ cvsEntry M (13 / 8) n n ∧ cvsEntry M (13 / 8) n n ≤ dHi n.natAbs := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp only [Int.natAbs_natCast] at hn ⊢
    exact diagCheck_sound hM (diag_check_all hn)
  · simp only [Int.natAbs_neg, Int.natAbs_natCast] at hn ⊢
    rw [cvsEntry_diag_neg hM]
    exact diagCheck_sound hM (diag_check_all hn)

end AEGIS.CvSDiagL138V1

#print axioms AEGIS.CvSDiagL138V1.diag_check_all
#print axioms AEGIS.CvSDiagL138V1.cvsEntry_diag_neg
#print axioms AEGIS.CvSDiagL138V1.diag_mem_v2

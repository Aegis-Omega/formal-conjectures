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
import CvSHcertL138C00V1
import CvSHcertL138C01V1
import CvSHcertL138C02V1
import CvSHcertL138C03V1
import CvSHcertL138C04V1
import CvSHcertL138C05V1
import CvSHcertL138C06V1
import CvSHcertL138C07V1
import CvSHcertL138C08V1
import CvSHcertL138C09V1
import CvSHcertL138C10V1
import CvSHcertL138C11V1
import CvSHcertL138C12V1
import CvSHcertL138C13V1
import CvSHcertL138C14V1
import CvSHcertL138C15V1
import CvSHcertL138C16V1
import CvSHcertL138C17V1
import CvSHcertL138C18V1
import CvSHcertL138C19V1
import CvSHcertL138C20V1
import CvSHcertL138C21V1
import CvSHcertL138C22V1
import CvSHcertL138C23V1
import CvSHcertL138C24V1
import CvSHcertL138C25V1
import CvSHcertL138C26V1
import CvSHcertL138C27V1
import CvSHcertL138C28V1
import CvSHcertL138C29V1

/-!
# `hcert` at 13/8 for every `t`

All 2981 low-band cells (zero-slack cells included) are contiguous from `0` to `1090` and pass `lowOk`; for `|t| ≥ 1090`
(the join `|t| = 1090` included) `CvSNoSlackL138V1.no_slack` with the same `dR`. The slack is `sTab Lall`. Not RH.
-/

namespace AEGIS.CvSHcertL138V1

open AEGIS.CvSHcertCoreL138V1 AEGIS.CvSNoSlackCoreL138V1 AEGIS.RHKreinZetaBridgeV1 AEGIS.RHKreinZetaBridgeV3

def Lall : List (ℕ × ℕ × ℕ) := AEGIS.CvSHcertL138C00V1.L ++ AEGIS.CvSHcertL138C01V1.L ++ AEGIS.CvSHcertL138C02V1.L ++ AEGIS.CvSHcertL138C03V1.L ++ AEGIS.CvSHcertL138C04V1.L ++ AEGIS.CvSHcertL138C05V1.L ++ AEGIS.CvSHcertL138C06V1.L ++ AEGIS.CvSHcertL138C07V1.L ++ AEGIS.CvSHcertL138C08V1.L ++ AEGIS.CvSHcertL138C09V1.L ++ AEGIS.CvSHcertL138C10V1.L ++ AEGIS.CvSHcertL138C11V1.L ++ AEGIS.CvSHcertL138C12V1.L ++ AEGIS.CvSHcertL138C13V1.L ++ AEGIS.CvSHcertL138C14V1.L ++ AEGIS.CvSHcertL138C15V1.L ++ AEGIS.CvSHcertL138C16V1.L ++ AEGIS.CvSHcertL138C17V1.L ++ AEGIS.CvSHcertL138C18V1.L ++ AEGIS.CvSHcertL138C19V1.L ++ AEGIS.CvSHcertL138C20V1.L ++ AEGIS.CvSHcertL138C21V1.L ++ AEGIS.CvSHcertL138C22V1.L ++ AEGIS.CvSHcertL138C23V1.L ++ AEGIS.CvSHcertL138C24V1.L ++ AEGIS.CvSHcertL138C25V1.L ++ AEGIS.CvSHcertL138C26V1.L ++ AEGIS.CvSHcertL138C27V1.L ++ AEGIS.CvSHcertL138C28V1.L ++ AEGIS.CvSHcertL138C29V1.L

set_option maxHeartbeats 0 in
theorem chain_q : lowChainOk ((0 : ℚ) / 2 ^ 20) Lall ((1142947840 : ℚ) / 2 ^ 20) = true := by
  have h0 := AEGIS.CvSHcertL138C00V1.ok
  have h1 := AEGIS.CvSHcertL138C01V1.ok
  have h2 := AEGIS.CvSHcertL138C02V1.ok
  have h3 := AEGIS.CvSHcertL138C03V1.ok
  have h4 := AEGIS.CvSHcertL138C04V1.ok
  have h5 := AEGIS.CvSHcertL138C05V1.ok
  have h6 := AEGIS.CvSHcertL138C06V1.ok
  have h7 := AEGIS.CvSHcertL138C07V1.ok
  have h8 := AEGIS.CvSHcertL138C08V1.ok
  have h9 := AEGIS.CvSHcertL138C09V1.ok
  have h10 := AEGIS.CvSHcertL138C10V1.ok
  have h11 := AEGIS.CvSHcertL138C11V1.ok
  have h12 := AEGIS.CvSHcertL138C12V1.ok
  have h13 := AEGIS.CvSHcertL138C13V1.ok
  have h14 := AEGIS.CvSHcertL138C14V1.ok
  have h15 := AEGIS.CvSHcertL138C15V1.ok
  have h16 := AEGIS.CvSHcertL138C16V1.ok
  have h17 := AEGIS.CvSHcertL138C17V1.ok
  have h18 := AEGIS.CvSHcertL138C18V1.ok
  have h19 := AEGIS.CvSHcertL138C19V1.ok
  have h20 := AEGIS.CvSHcertL138C20V1.ok
  have h21 := AEGIS.CvSHcertL138C21V1.ok
  have h22 := AEGIS.CvSHcertL138C22V1.ok
  have h23 := AEGIS.CvSHcertL138C23V1.ok
  have h24 := AEGIS.CvSHcertL138C24V1.ok
  have h25 := AEGIS.CvSHcertL138C25V1.ok
  have h26 := AEGIS.CvSHcertL138C26V1.ok
  have h27 := AEGIS.CvSHcertL138C27V1.ok
  have h28 := AEGIS.CvSHcertL138C28V1.ok
  have h29 := AEGIS.CvSHcertL138C29V1.ok
  have h := lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append (lowChainOk_append h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24) h25) h26) h27) h28) h29
  unfold Lall
  exact h

theorem chain_all : lowChainOk 0 Lall 1090 = true := by
  have h := chain_q
  norm_num at h
  exact h

/-- **`hcert`**: `0 ≤ Wt t (ScertM 5 t − 11/10) + Σ_l 2 Re(d'_l (it)^{j_l} e^{it·327/200}) + Wt t · sTab Lall t` for every `t`. -/
theorem hcert (t : ℝ) : 0 ≤ Wt t * (ScertM 5 t - 11 / 10) + B t + Wt t * sTab Lall t :=
  hcert_of_chain chain_all t

end AEGIS.CvSHcertL138V1

#print axioms AEGIS.CvSHcertL138V1.chain_q
#print axioms AEGIS.CvSHcertL138V1.chain_all
#print axioms AEGIS.CvSHcertL138V1.hcert

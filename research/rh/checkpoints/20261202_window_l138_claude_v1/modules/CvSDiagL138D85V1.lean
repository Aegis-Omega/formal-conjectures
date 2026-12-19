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
import CvSDiagL138DataV1

/-! The v2 diagonal boxes `n = 85, …, 87` at `L = 13/8`, each checked by `decide +kernel`. Not RH. -/

namespace AEGIS.CvSDiagL138D85V1

open AEGIS.CvSDiagL138DataV1

set_option maxRecDepth 100000 in
theorem c85 : chk 85 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c86 : chk 86 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c87 : chk 87 1 = true := by decide +kernel

end AEGIS.CvSDiagL138D85V1

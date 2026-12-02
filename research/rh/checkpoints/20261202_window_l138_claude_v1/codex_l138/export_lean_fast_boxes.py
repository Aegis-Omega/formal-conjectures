"""Generate chunked integer lookups for the pinned endpoint table."""
from hashlib import sha256
import json
from pathlib import Path

root = Path(__file__).resolve().parent
raw = (root / "boxes_l138.json").read_bytes()
assert sha256(raw).hexdigest() == "f052da94bcc77ee4d9f50d4647e1a166806a8ff5d1a04657e8a7d8877ff35e43"
table = json.loads(raw)
width = 32

header = """import CvSL138BoxDataV1
import Mathlib.Algebra.Order.Group.Int

namespace AEGIS.CvSL138FastBoxDataV1

open AEGIS.CvSL138BoxDataV1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem chunk_lookup {α : Type} (ss : List (List α)) (hs : ∀ s ∈ ss, s.length = 32)
    (n : Nat) : ss.flatten[n]? = (ss[n / 32]?.getD [])[n % 32]? := by
  induction ss generalizing n with
  | nil => simp
  | cons s ss ih =>
    have hlen := hs s (List.mem_cons_self)
    rw [List.flatten_cons]
    by_cases hn : n < 32
    · rw [List.getElem?_append_left (by rw [hlen]; exact hn),
        Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn, List.getElem?_cons_zero]
      rfl
    · have hq : n / 32 = (n - 32) / 32 + 1 := by omega
      have hr : n % 32 = (n - 32) % 32 := by omega
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, hq, hr, List.getElem?_cons_succ]
      exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) _

"""
parts = [header]
for name, key in (("tau", "tau"), ("diag", "diagonal")):
    rows = table[key]
    size = len(rows)
    padding = (-size) % width
    padded = rows + [(0, 0)] * padding
    chunks = [padded[i:i + width] for i in range(0, len(padded), width)]
    rendered = ",\n".join("  [" + ", ".join(f"({lo}, {hi})" for lo, hi in chunk) + "]" for chunk in chunks)
    parts.append(f"""private def {name}Chunks : List (List (Int × Int)) := [
{rendered}
]

private theorem {name}Lengths : ∀ s ∈ {name}Chunks, s.length = 32 := by
  intro s h
  have H : {name}Chunks.all (fun s => decide (s.length = 32)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp H) s h)

private theorem {name}Flat : {name}Chunks.flatten = {name}Data.toList ++ List.replicate {padding} (0, 0) := rfl

def {name}At (n : Nat) : Int × Int :=
  if n < {size} then (({name}Chunks[n / 32]?.getD [])[n % 32]?).getD (0, 0) else (0, 0)

theorem {name}At_eq (n : Nat) : {name}At n = {name}Data[n]?.getD (0, 0) := by
  by_cases h : n < {size}
  · unfold {name}At
    rw [if_pos h, ← chunk_lookup {name}Chunks {name}Lengths, {name}Flat,
      List.getElem?_append_left (by simpa only [Array.length_toList, table_sizes.{1 if name == 'tau' else 2}] using h),
      Array.getElem?_toList]
  · have hsize : {name}Data.size ≤ n := by
      rw [table_sizes.{1 if name == 'tau' else 2}]
      exact Nat.le_of_not_lt h
    simp only [{name}At, if_neg h, Array.getElem?_eq_none hsize, Option.getD_none]

""")
parts.append("""def fastTauBox (n : Int) : Int × Int :=
  let (lo, hi) := tauAt n.natAbs
  if n < 0 then (-hi, -lo) else (lo, hi)

def fastDiagBox (n : Int) : Int × Int := diagAt n.natAbs

theorem fastTauBox_eq (n : Int) : fastTauBox n = tauBox n := by
  simp only [fastTauBox, tauBox, tauAt_eq]

theorem fastDiagBox_eq (n : Int) : fastDiagBox n = diagonalBox n :=
  diagAt_eq _

end AEGIS.CvSL138FastBoxDataV1

#print axioms AEGIS.CvSL138FastBoxDataV1.fastTauBox_eq
#print axioms AEGIS.CvSL138FastBoxDataV1.fastDiagBox_eq
""")
(root / "lean" / "generated" / "CvSL138FastBoxDataV1.lean").write_text("".join(parts))

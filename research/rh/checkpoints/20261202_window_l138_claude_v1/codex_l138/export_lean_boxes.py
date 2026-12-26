"""Export the pinned tau and diagonal boxes as integer Lean literals."""
from hashlib import sha256
import json
from pathlib import Path

root = Path(__file__).resolve().parent
raw = (root / "boxes_l138.json").read_bytes()
assert sha256(raw).hexdigest() == "f052da94bcc77ee4d9f50d4647e1a166806a8ff5d1a04657e8a7d8877ff35e43"
table = json.loads(raw)
assert table["scale_power2"] == 48
assert len(table["tau"]) == 1501 and len(table["diagonal"]) == 361
assert table["tau"][0] == [0, 0]
output = root / "lean" / "generated" / "CvSL138BoxDataV1.lean"
output.parent.mkdir(exist_ok=True)
parts = ["import Lean\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nnamespace AEGIS.CvSL138BoxDataV1\n\n"]
for name, box in (("tau", table["tau"]), ("diag", table["diagonal"])):
    parts.append(f"def {name}Data : Array (Int × Int) := #[\n")
    parts.append(",\n".join(f"  ({lo}, {hi})" for lo, hi in box))
    parts.append("\n]\n\n")
parts.append("""def tauBox (k : Int) : Int × Int :=
  let (lo, hi) := tauData[k.natAbs]?.getD (0, 0)
  if k < 0 then (-hi, -lo) else (lo, hi)

def diagonalBox (n : Int) : Int × Int :=
  diagData[n.natAbs]?.getD (0, 0)

theorem table_sizes : tauData.size = 1501 ∧ diagData.size = 361 := by decide +kernel

end AEGIS.CvSL138BoxDataV1
""")
output.write_text("".join(parts))

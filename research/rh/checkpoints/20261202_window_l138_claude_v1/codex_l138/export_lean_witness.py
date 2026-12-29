"""Export the pinned interval entries and its existing factor to Lean literals."""
from hashlib import sha256
import json
from pathlib import Path

root = Path(__file__).resolve().parent
matrix_path = root / "matrix_analytic_boxes.json"
table_path = root / "boxes_l138.json"
witness_path = root / "analytic_witness.json"
receipt = json.loads((root / "analytic_certificate.json").read_bytes())
matrix_hash = "fc21715829d5cf135cb49a5e6ba9f937ffabf4e307654e277e390bf023f7624b"
table_hash = "f052da94bcc77ee4d9f50d4647e1a166806a8ff5d1a04657e8a7d8877ff35e43"
assert sha256(matrix_path.read_bytes()).hexdigest() == receipt["matrix_sha256"] == matrix_hash
assert sha256(table_path.read_bytes()).hexdigest() == receipt["table_sha256"] == table_hash
assert sha256(witness_path.read_bytes()).hexdigest() == receipt["witness_sha256"]
matrix = json.loads(matrix_path.read_bytes())
witness = json.loads(witness_path.read_bytes())
assert matrix["scale_power2"] == 112 and witness["factor_bits"] == 64
assert matrix["coordinates"] == [k for k in range(-360, 361) if k not in (0, 1)]
assert matrix["table_sha256"] == table_hash and witness["matrix_sha256"] == matrix_hash
assert witness["shift"] == receipt["diagonal_shift"] == 932365578124365088090488832
assert receipt["maximum_row_error"] == 478681258468927684330038
N = 719
assert [len(row) for row in witness["factor"]] == list(range(1, N + 1))
factor = [row + [0] * (N - len(row)) for row in witness["factor"]]
B = max(abs(a) for row in factor for a in row)
bits = (N * N * (2 * B) ** 2).bit_length()
neg_exponents = [-e for e in receipt["diagonal_scaling_exponents"]]
assert max(neg_exponents) * 2 <= 128 - 112 and min(neg_exponents) >= 0
out = root / "lean" / "generated"
out.mkdir(exist_ok=True)
core = "CvSL138IntegerCheckV1"
namespace = "AEGIS.CvSL138IntegerCheckV1"
stride = 16

def listing(items):
    return "[" + ", ".join(map(str, items)) + "]"

def packed(row):
    return sum((a + B) << (bits * i) for i, a in enumerate(row))

def write(name, imports, content):
    (out / f"{name}.lean").write_text(
        "".join(f"import {i}\n" for i in imports) +
        "\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        f"namespace {namespace}\n\n{content}\nend {namespace}\n"
    )

write("CvSL138FactorParamsV1", [core],
      f"def B : Nat := {B}\ndef bits : Nat := {bits}\n"
      "theorem base_ok : dim * dim * (2 * B * (2 * B)) < 2 ^ bits := by decide +kernel\n")
col_modules = []
col_part_names = []
for start in range(0, N, stride):
    name = f"CvSL138Cols{start:03}V1"
    col_modules.append(name)
    part = f"cols{start:03}"
    col_part_names.append(part)
    content = []
    for i in range(start, min(start + stride, N)):
        row = factor[i]
        content.append(f"def factorRow{i:03} : FactorRow := "
                       f"⟨{sum(row)}, {hex(packed(row))}, {hex(packed(row[::-1]))}⟩\n")
    content.append(f"def {part} : List (FactorRow × Nat) := " +
                   listing(f"(factorRow{i:03}, {neg_exponents[i]})"
                           for i in range(start, min(start + stride, N))) + "\n")
    write(name, ["CvSL138FactorParamsV1"], "".join(content))
write("CvSL138ColumnsV1", col_modules,
      "def cols : List (FactorRow × Nat) := " + " ++ ".join(col_part_names) + "\n")
for start in range(0, N, stride):
    batch = range(start, min(start + stride, N))
    content = []
    for i in batch:
        content.append(f"def entries{i:03} : List Entry := " +
                       listing(f"⟨{m}, {r}⟩" for m, r in
                               zip(matrix["mid"][i], matrix["radius"][i], strict=True)) + "\n")
        content.append(f"def factor{i:03} : List Int := " + listing(factor[i]) + "\n")
        content.append(f"theorem valid{i:03} : factorRow{i:03}.valid bits B factor{i:03} = true "
                       ":= by decide +kernel\n")
        content.append(f"theorem row{i:03} : checkRow bits B {i} {neg_exponents[i]} "
                       f"entries{i:03} factorRow{i:03} cols = true := by decide +kernel\n")
    write(f"CvSL138Rows{start:03}V1", ["CvSL138ColumnsV1"], "".join(content))

row_imports = [f"CvSL138Rows{s:03}V1" for s in range(0, N, stride)]
bindings = ["open AEGIS.CvSL138WitnessTransferV1", "",
            "def witnesses : List (VerifiedRow bits B cols) := ["]
for i in range(N):
    suffix = "," if i + 1 < N else ""
    bindings.append(f"  ⟨{i}, {neg_exponents[i]}, factorRow{i:03}, factor{i:03}, "
                    f"entries{i:03}, valid{i:03}, row{i:03}⟩{suffix}")
bindings += [
    "]",
    "theorem witness_length : witnesses.length = dim := by decide +kernel",
    "theorem witness_indices : witnesses.map (·.index) = List.range dim := by decide +kernel",
    "theorem witness_columns : witnesses.map (fun r => (r.packed, r.exponent)) = cols := rfl",
    "def witness : Fin dim → VerifiedRow bits B cols := indexed witnesses witness_length",
    "",
    "open scoped BigOperators ComplexConjugate in",
    "theorem matrix_nonneg (A : Fin dim → Fin dim → ℝ) (hs : ∀ i j, A i j = A j i)",
    "    (ha : ∀ i j, let e := (witness i).entries.getD j.val ⟨0, 0⟩",
    "      |A i j - (e.mid : ℝ) / 2 ^ matrixBits| ≤ (e.rad : ℝ) / 2 ^ matrixBits)",
    "    (z : Fin dim → ℂ) : 0 ≤ (∑ i, ∑ j, conj (z i) * z j * (A i j : ℂ)).re :=",
    "  positive_of_checked witness (indexed_index witnesses witness_length witness_indices)",
    "    (indexed_column witnesses witness_length witness_columns) base_ok A hs ha z",
    "",
    "#print axioms AEGIS.CvSL138IntegerCheckV1.matrix_nonneg",
]
write("CvSL138MatrixWitnessV1",
      ["CvSL138WitnessTransferV1", *row_imports], "\n".join(bindings) + "\n")

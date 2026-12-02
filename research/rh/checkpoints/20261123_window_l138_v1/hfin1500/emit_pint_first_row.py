#!/usr/bin/env python3
"""Export a split kernel replay of row zero of the exact stored Gram witness."""

import argparse
from hashlib import sha256
from pathlib import Path
import pickle


def load(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"{path.name}: SHA-256 mismatch")
    return pickle.loads(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    p = load(args.artifacts / "rr43_data.pkl",
             "876520105b5e10ce8a3088ee5a4d8e6dde76b535e7f34eb59e58986f90712398")
    cert = load(args.artifacts / "cert43_96.pkl",
                "73801bd26650f0422c3f7a3b42c4519493d8acf631c8720edab3570f3a0555e8")
    n = len(p["P"])
    assert n == 719 and p["Pscale"] == 528 and cert["certificate_Pscale"] == 512
    assert cert["q"] == 96 and len(cert["dd"]) == len(cert["L"]) == n
    assert all(len(row) == n for row in p["P"]) and all(len(row) == n for row in cert["L"])
    assert all(x == 0 for x in cert["L"][0][1:])
    d0, l00 = cert["dd"][0], cert["L"][0][0]
    lines = [f"""import Hfin1500PackedSound

namespace AEGIS.Hfin1500PackedPilot

open AEGIS.Hfin1500Binding AEGIS.CvSPackedGramV1

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

def rowZeroResidual : ℕ → List (ℤ × ℕ × ℤ) → ℤ
  | _, [] => 0
  | j, (p, dj, c) :: rest =>
      errAt {cert['eps']} 0 j ({l00} * c)
        (packedInterval p {d0} dj) + rowZeroResidual (j + 1) rest

theorem rowZeroResidual_append (j : ℕ) (xs ys : List (ℤ × ℕ × ℤ)) :
    rowZeroResidual j (xs ++ ys) =
      rowZeroResidual j xs + rowZeroResidual (j + xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [rowZeroResidual]
  | cons a xs ih =>
    rcases a with ⟨p, dj, c⟩
    simp only [List.cons_append, rowZeroResidual, List.length_cons, ih, add_assoc,
      Nat.add_comm]
"""]

    def literal(x):
        return f"({x})" if x < 0 else str(x)

    nblocks, total, block_sums = 0, 0, []
    for start in range(0, n, 24):
        end = min(start + 24, n)
        entries = []
        subtotal = 0
        for j in range(start, end):
            x, dj, l = p["P"][0][j], cert["dd"][j], cert["L"][j][0]
            entries.append(f"  ({literal(x)}, {dj}, {literal(l)})")
            lo = x // 2**(416 + d0 + dj)
            g = l00 * l + (cert["eps"] if j == 0 else 0)
            subtotal += max(lo + 1 - g, g - lo)
        lines.append(
            f"def block{nblocks} : List (ℤ × ℕ × ℤ) := [\n"
            + ",\n".join(entries) + "]\n"
            + f"theorem len{nblocks} : block{nblocks}.length = {end-start} := rfl\n"
            + f"theorem check{nblocks} : rowZeroResidual {start} block{nblocks} = {subtotal} := by\n"
            + "  decide +kernel\n"
        )
        total += subtotal
        block_sums.append((start, end, subtotal))
        nblocks += 1
    suffix_total = 0
    for i, (start, end, subtotal) in reversed(list(enumerate(block_sums))):
        suffix_total += subtotal
        if i == nblocks - 1:
            lines.append(f"def suffix{i} := block{i}\n"
                         f"theorem suffix_check{i} : rowZeroResidual {start} suffix{i} = {subtotal} := check{i}")
            continue
        lines.append(f"""def suffix{i} := block{i} ++ suffix{i+1}
theorem suffix_check{i} : rowZeroResidual {start} suffix{i} = {suffix_total} := by
  rw [suffix{i}, rowZeroResidual_append, len{i}, check{i}]
  change {subtotal} + rowZeroResidual {end} suffix{i+1} = {suffix_total}
  rw [suffix_check{i+1}] <;> decide +kernel""")
    lines.append(f"""
/-- All entries of row zero of Pint, paired with dd and the first column of L. -/
def rowZeroData : List (ℤ × ℕ × ℤ) := suffix0

theorem rowZero_exact_residual : rowZeroResidual 0 rowZeroData = {total} := suffix_check0

theorem rowZero_checked : rowZeroResidual 0 rowZeroData ≤ {cert['eta']} := by
  rw [rowZero_exact_residual]
  decide +kernel

end AEGIS.Hfin1500PackedPilot

#print axioms AEGIS.Hfin1500PackedPilot.rowZero_exact_residual
#print axioms AEGIS.Hfin1500PackedPilot.rowZero_checked
""")
    with args.output.open("x") as stream:
        stream.write("\n".join(lines))


if __name__ == "__main__":
    main()

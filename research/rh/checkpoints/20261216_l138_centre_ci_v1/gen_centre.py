#!/usr/bin/env python3
"""Generate the sharded kernel check of CentreIntervals for the L138 witness.

Each chunk theorem runs `decide +kernel` on at most CHUNK pairs (i <= j) of
`checkPair E i j`, so the kernel cache stays small. Chunks are joined into
`upperRow E i = true` per row, rows into one range per module, and the
modules into `checkRange (upperRow E) 0 719 = true` in the final module.
"""
import argparse
from pathlib import Path

DIM = 719
HEADER = """/-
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
"""


def chain(names, f, start, lens):
    """Join adjacent ranges. All implicit arguments of `joinRanges` are given
    explicitly: letting the elaborator infer them from nested sums made one
    row join take ~1100 s instead of ~3 s."""
    expr, acc = names[0], lens[0]
    for n, m in zip(names[1:], lens[1:]):
        expr = f"(joinRanges (f := {f}) (i := {start}) (n := {acc}) (m := {m}) {expr} {n})"
        acc += m
    return expr


def tree(items, f):
    """Join adjacent ranges `(proof, start, length)` as a balanced tree, so the
    term depth is logarithmic: a linear chain over all parts exceeded
    `maxRecDepth` in CI run 49767942307."""
    if len(items) == 1:
        return items[0]
    h = len(items) // 2
    le, ls, ll = tree(items[:h], f)
    re_, _, rl = tree(items[h:], f)
    return (f"(joinRanges (f := {f}) (i := {ls}) (n := {ll}) (m := {rl}) {le} {re_})", ls, ll + rl)


def part_module(k, a, b, chunk):
    out = [HEADER, "import CvSL138CentreUpperBaseV1", "",
           "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
           "namespace AEGIS.CvSL138CentreUpperV1",
           "open AEGIS.CvSL138CentreFastV1 AEGIS.CvSL138AllowanceRangeV1", ""]
    rows = []
    for i in range(a, b):
        names, lens = [], []
        for s in range(i, DIM, chunk):
            n = min(chunk, DIM - s)
            name = f"c{i}_{s}"
            out.append(f"theorem {name} : checkRange (atPosition E {i}) {s} {n} = true := by")
            out.append("  decide +kernel")
            names.append(name)
            lens.append(n)
        out.append(f"theorem row{i} : upperRow E {i} = true :=")
        out.append(f"  {chain(names, f'(atPosition E {i})', i, lens)}")
        out.append(f"theorem one{i} : checkRange (upperRow E) {i} 1 = true := single row{i}")
        out.append("")
        rows.append(f"one{i}")
    out.append(f"theorem part{k:02d} : checkRange (upperRow E) {a} {b - a} = true :=")
    out.append(f"  {chain(rows, '(upperRow E)', a, [1] * len(rows))}")
    out.append("")
    out.append("end AEGIS.CvSL138CentreUpperV1")
    out.append("")
    out.append(f"#print axioms AEGIS.CvSL138CentreUpperV1.part{k:02d}")
    return "\n".join(out) + "\n"


def final_module(parts):
    imports = "\n".join(f"import CvSL138CentreUpper{k:02d}V1" for k, _, _ in parts)
    return f"""{HEADER}
{imports}
import CvSL138CentreJoinV1

/-! `CentreIntervals` for the fixed L138 witness, from the sharded kernel checks. -/

namespace AEGIS.CvSL138CentreUpperV1
open AEGIS.CvSL138CentreFastV1 AEGIS.CvSL138AllowanceRangeV1

set_option maxRecDepth 100000 in
theorem upper_all : checkRange (upperRow E) 0 {DIM} = true :=
  {tree([(f"part{k:02d}", a, b - a) for k, a, b in parts], '(upperRow E)')[0]}

theorem centreIntervals : AEGIS.CvSL138ChecksV1.CentreIntervals :=
  centreIntervals_of_upper upper_all

open Finset AEGIS.CvSL138CentredMatrixV1 AEGIS.CvSL138GramFormV1 AEGIS.CvSL138CentredTransferV1
  AEGIS.CvSL138BoxDataV1 in
/-- The compressed L138 gap is nonnegative for every E and τ in the boxes. -/
theorem compressedGap_nonneg (E' : ℤ → ℤ → ℝ) (τ : ℤ → ℝ)
    (hE : ∀ (m : ℤ) (n : Band), m ∈ Icc (-1500 : ℤ) 1500 →
      |E' m n - entryMid m n| ≤ entryRadius m n)
    (hτ : ∀ n : Band, |τ n - midpoint (tauBox n)| ≤ radius (tauBox n))
    (z : Fin 719 → ℂ) : 0 ≤ form (compressedGap E' τ) z :=
  compressedGap_nonneg_of_upper upper_all E' τ hE hτ z

end AEGIS.CvSL138CentreUpperV1

#print axioms AEGIS.CvSL138CentreUpperV1.upper_all
#print axioms AEGIS.CvSL138CentreUpperV1.centreIntervals
#print axioms AEGIS.CvSL138CentreUpperV1.compressedGap_nonneg
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--chunk", type=int, default=48)
    p.add_argument("--target", type=int, default=700, help="pairs per module")
    p.add_argument("--rows", type=str, help="only rows a:b (local test)")
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    if args.rows:
        a, b = map(int, args.rows.split(":"))
        bounds = [(0, a, b)]
    else:
        bounds, a, acc = [], 0, 0
        for i in range(DIM):
            acc += DIM - i
            if acc >= args.target or i == DIM - 1:
                bounds.append((len(bounds), a, i + 1))
                a, acc = i + 1, 0
    order = []
    for k, a, b in bounds:
        name = f"CvSL138CentreUpper{k:02d}V1"
        (args.out / f"{name}.lean").write_text(part_module(k, a, b, args.chunk))
        order.append(name)
    if not args.rows:
        (args.out / "CvSL138CentreIntervalsV1.lean").write_text(final_module(bounds))
    (args.out / "parts.txt").write_text("\n".join(order) + "\n")
    print(len(bounds), "modules")


if __name__ == "__main__":
    main()

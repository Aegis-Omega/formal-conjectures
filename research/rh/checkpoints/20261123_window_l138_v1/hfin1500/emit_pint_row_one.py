#!/usr/bin/env python3
"""Export row 1 of the stored Gram residual, in replayable Lean blocks."""

from hashlib import sha256
from pathlib import Path
import pickle
import sys
from time import perf_counter

root, work = map(Path, sys.argv[1:])
pfile = root / "rr43_data.pkl"
lfile = root / "cert43_96.pkl"
start_time = perf_counter()
pbytes, lbytes = pfile.read_bytes(), lfile.read_bytes()
if sha256(pbytes).hexdigest() != "876520105b5e10ce8a3088ee5a4d8e6dde76b535e7f34eb59e58986f90712398":
    raise ValueError("Pint hash changed")
if sha256(lbytes).hexdigest() != "73801bd26650f0422c3f7a3b42c4519493d8acf631c8720edab3570f3a0555e8":
    raise ValueError("factor hash changed")
p, cert = pickle.loads(pbytes), pickle.loads(lbytes)
n, index, block_size = 719, 1, 24
matrix, dd, factor = p["P"], cert["dd"], cert["L"]
assert p["Pscale"] == 528 and cert["certificate_Pscale"] == 512 and cert["q"] == 96
assert len(matrix) == len(factor) == len(dd) == n
assert all(len(r) == n for r in matrix) and all(len(r) == n for r in factor)
assert not any(factor[index][2:])
print(f"Read, hash and decode both pickle files: {perf_counter()-start_time:.3f} s")

def put(name, source):
    with (work / f"{name}.lean").open("x") as dest:
        dest.write(source)

a, b = factor[index][:2]
eps, eta = cert["eps"], cert["eta"]
put("HfinRowOneCore", f"""import Hfin1500PackedSound

namespace AEGIS.Hfin1500RowOne
open AEGIS.Hfin1500Binding AEGIS.CvSPackedGramV1

/-- Row 1 of the triangular factor has only two possibly nonzero entries. -/
def residual : ℕ → List (ℤ × ℕ × ℤ × ℤ) → ℤ
  | _, [] => 0
  | j, (p, d, l0, l1) :: rest =>
    errAt {eps} 1 j ({a} * l0 + {b} * l1)
      (packedInterval p {dd[index]} d) + residual (j+1) rest

theorem residual_append (j : ℕ) (xs ys : List (ℤ × ℕ × ℤ × ℤ)) :
    residual j (xs ++ ys) = residual j xs + residual (j + xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [residual]
  | cons x xs ih =>
    rcases x with ⟨p, d, l0, l1⟩
    simp only [List.cons_append, residual, List.length_cons, ih, add_assoc, Nat.add_comm]

end AEGIS.Hfin1500RowOne
""")
blocks = []
for j0 in range(0, n, block_size):
    j1, k = min(n, j0+block_size), len(blocks)
    entries, total = [], 0
    for j in range(j0, j1):
        x, d = matrix[index][j], dd[j]
        l0, l1 = factor[j][:2]
        lo = x // (2 ** (416 + dd[index] + d))
        g = a*l0 + b*l1 + (eps if j == index else 0)
        total += max(lo+1-g, g-lo)
        entries.append(f"  (({x}), {d}, ({l0}), ({l1}))")
    name = f"HfinRowOneBlock{k:02}"
    put(name, f"""import HfinRowOneCore

namespace AEGIS.Hfin1500RowOne
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 600
def block{k} : List (ℤ × ℕ × ℤ × ℤ) := [
{",".join(entries)}]
theorem len{k} : block{k}.length = {j1-j0} := rfl

set_option profiler true in
theorem check{k} : residual {j0} block{k} = {total} := by decide +kernel

end AEGIS.Hfin1500RowOne
""")
    blocks.append((name, j0, j1, total))
lines = [f"import {name}" for name, _, _, _ in blocks]
lines += ["", "namespace AEGIS.Hfin1500RowOne", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
total = 0
for k in reversed(range(len(blocks))):
    _, start, end, subtotal = blocks[k]
    total += subtotal
    if k+1 == len(blocks):
        lines += [f"def suffix{k} := block{k}",
                  f"theorem proof{k} : residual {start} suffix{k} = {total} := check{k}"]
    else:
        lines += [f"def suffix{k} := block{k} ++ suffix{k+1}",
                  f"theorem proof{k} : residual {start} suffix{k} = {total} := by",
                  f"  rewrite [suffix{k}, residual_append, len{k}, check{k}]",
                  f"  change {subtotal} + residual {end} suffix{k+1} = {total}",
                  f"  rewrite [proof{k+1}]",
                  "  decide +kernel"]
lines += [f"theorem row_one_exact : residual 0 suffix0 = {total} := proof0",
          f"theorem row_one_checked : residual 0 suffix0 ≤ {eta} := by",
          "  rw [row_one_exact]", "  decide +kernel",
          "end AEGIS.Hfin1500RowOne", "",
          "#print axioms AEGIS.Hfin1500RowOne.row_one_exact",
          "#print axioms AEGIS.Hfin1500RowOne.row_one_checked", ""]
put("HfinRowOne", "\n".join(lines))
print(f"Emitted {len(blocks)} blocks, row {index}, columns 0..{n-1}. Total export {perf_counter()-start_time:.3f} s")

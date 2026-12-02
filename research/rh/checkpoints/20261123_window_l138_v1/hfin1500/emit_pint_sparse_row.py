#!/usr/bin/env python3
"""Export one stored Gram residual row with shared imports and small kernel blocks."""

from hashlib import sha256
from pathlib import Path
import pickle
import sys
from time import perf_counter

root, work = map(Path, sys.argv[1:3])
index = int(sys.argv[3])
pfile = root / "rr43_data.pkl"
lfile = root / "cert43_96.pkl"
start_time = perf_counter()
pbytes, lbytes = pfile.read_bytes(), lfile.read_bytes()
if sha256(pbytes).hexdigest() != "876520105b5e10ce8a3088ee5a4d8e6dde76b535e7f34eb59e58986f90712398":
    raise ValueError("Pint hash changed")
if sha256(lbytes).hexdigest() != "73801bd26650f0422c3f7a3b42c4519493d8acf631c8720edab3570f3a0555e8":
    raise ValueError("factor hash changed")
p, cert = pickle.loads(pbytes), pickle.loads(lbytes)
n, block_size = 719, 24
if not 2 <= index < n:
    raise ValueError("row index must be in 2..718")
matrix, dd, factor = p["P"], cert["dd"], cert["L"]
assert p["Pscale"] == 528 and cert["certificate_Pscale"] == 512 and cert["q"] == 96
assert len(matrix) == len(factor) == len(dd) == n
assert all(len(r) == n for r in matrix) and all(len(r) == n for r in factor)
assert not any(factor[index][index+1:])
print(f"Read, hash and decode both pickle files: {perf_counter()-start_time:.3f} s")

pieces = []
def lit(x):
    return f"({x})" if x < 0 else str(x)
def lean_list(xs):
    return "[" + ", ".join(map(lit, xs)) + "]"
a = factor[index][:index+1]
eps, eta = cert["eps"], cert["eta"]
mod = f"HfinPackedRow{index:03}"
ns = f"AEGIS.{mod}"
pieces.append(f"""import Hfin1500PackedSound
namespace {ns}
open AEGIS.Hfin1500Binding AEGIS.CvSPackedGramV1

def rowFactor : List ℤ := {lean_list(a)}
def residual : ℕ → List (ℤ × ℕ × List ℤ) → ℤ
  | _, [] => 0
  | j, (p, d, v) :: rest =>
    errAt {eps} {index} j ((List.zipWith (· * ·) rowFactor v).sum)
      (packedInterval p {dd[index]} d) + residual (j+1) rest

theorem residual_append (j : ℕ) (xs ys : List (ℤ × ℕ × List ℤ)) :
    residual j (xs ++ ys) = residual j xs + residual (j + xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [residual]
  | cons x xs ih =>
    rcases x with ⟨p, d, v⟩
    simp only [List.cons_append, residual, List.length_cons, ih, add_assoc, Nat.add_comm]
""")
blocks = []
for j0 in range(0, n, block_size):
    j1, k = min(n, j0+block_size), len(blocks)
    entries, total = [], 0
    for j in range(j0, j1):
        x, d = matrix[index][j], dd[j]
        v = factor[j][:index+1]
        lo = x // (2 ** (416 + dd[index] + d))
        g = sum(x*y for x,y in zip(a,v)) + (eps if j == index else 0)
        total += max(lo+1-g, g-lo)
        entries.append(f"  (({x}), {d}, {lean_list(v)})")
    name = f"HfinRowOneBlock{k:02}"
    pieces.append(f"""
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 600
def block{k} : List (ℤ × ℕ × List ℤ) := [
{",".join(entries)}]
theorem len{k} : block{k}.length = {j1-j0} := rfl

set_option profiler true in
theorem check{k} : residual {j0} block{k} = {total} := by decide +kernel

""")
    blocks.append((name, j0, j1, total))
lines = []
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
lines += [f"theorem row_exact : residual 0 suffix0 = {total} := proof0",
          f"theorem row_checked : residual 0 suffix0 ≤ {eta} := by",
          "  rw [row_exact]", "  decide +kernel",
          f"end {ns}", "",
          f"#print axioms {ns}.row_exact",
          f"#print axioms {ns}.row_checked", ""]
with (work / f"{mod}.lean").open("x") as out:
    out.write("\n".join(pieces+lines))
print(f"Emitted {len(blocks)} blocks, row {index}, columns 0..{n-1}. Total export {perf_counter()-start_time:.3f} s")

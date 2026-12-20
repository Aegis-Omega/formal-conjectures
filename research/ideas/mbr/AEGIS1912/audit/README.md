# Proof dependencies and replay

The evidence here belongs to the checked declaration `AegisOmega.riemannHypothesis`. The proof never imports these tools. The extension about primitive characters has its own receipt. The primary replay covers the RH proof and its actual dependencies.

## Read the proof graph without Lean

Use Python 3.11 or later. The accompanying data file `AEGIS-1912-Scope.tsv.xz` is 9,971,128 bytes. Its SHA-256 is `80f15df123082b021b583ab7eed86146c6d061dd8e5a42417d6aa639e0b67cd3`. The reader accepts either this file or its uncompressed TSV. It checks the raw SHA-256 before reporting a path.

```bash
python3 -I proof_path.py "$GRAPH" --path \
  --ask RiemannHypothesis \
  --ask AegisOmega.Discrete.Lift.fourth_power_cost \
  --ask New.exists_entireL_quadTwist_ne_zero
python3 -I proof_path.py "$GRAPH" --path \
  --goal AegisOmega.Discrete.Lift.fourth_power_cost \
  --ask New.Data.integral_forms_long \
  --ask RiemannHypothesis --ask New.Data.star_inequality
```

See [the terminal trace](path-root.log) and [the arithmetic trace](path.log). `TYPE` means an expression in the type, `BODY` means a reference from the stored value or proof and `STRUCTURAL` marks inductive, recursor or quotient links. The output distinguishes no path from the selected root and names outside the entire slice. The count includes the selected root. A path describes an occurrence in this proof. Another proof may use different inputs.

## Independent reconstruction of the graph

Use the index and all 32 files from the terminal export. Verify `logs/SLICE.sha256` first. The tools ending in `.lean.in` are Lean source templates outside the proof's module set. Run the examples from this audit directory with absolute paths. `TMP` is a new empty directory. `SLICE` is the directory with the 33 objects and three text files. `H` points to the parent of this audit directory. The Linux toolchain is the one in [PINS.json](../PINS.json).

```bash
set -euo pipefail
ulimit -s 262144
for file in Scope Dual ExternalBind ExternalTypes AegisRelativeCostV1; do
  cp "$file.lean.in" "$TMP/$file.lean"
done
opts=(--trust=0 -j1 --tstack=65536 -DwarningAsError=true)
LEAN_PATH="" lean "${opts[@]}" --run "$TMP/Scope.lean" "$SLICE" "$TMP/Scope.tsv"
python3 -I scope.py "$TMP/Scope.tsv" "$SLICE/AegisRHClosure.owners.tsv" \
  "$SLICE/AegisRHClosure.edges.tsv" Dual.log "$TMP/INTERFACE.tsv"
cmp INTERFACE.tsv "$TMP/INTERFACE.tsv"
```

Each row represents a declaration. The fields are the name, direct references in the type, references in the value and structural links. Numeric references use zero-based row numbers. The uncompressed graph is bound to this export, including order. [Scope.log](Scope.log) records the export. [SCOPE.log](SCOPE.log) reports path checks and a deliberately added dependency in an in-memory copy. The original graph stays intact.

The first disjointness check stopped on [one owner overlap](owner-first.log). `Dual.lean.in` reads the equation theorem from the local module and LongForms separately. It checks the two original declarations, including both raw expressions, before the environments are combined. The published `scope.py` uses the archived receipt and rejects any additional overlap. To run the direct comparison yourself, point `OBJ` at the 796 compiled inputs and `LOCAL` at the compiled local files. `LIBS` contains the package search path from [PINS.json](../PINS.json) in the recorded order. Do not add any AEGIS module to `LIBS` or `OBJ` for the external-only test. If using a combined build, copy only the `New` and `Lib` directories to a separate directory.

```bash
LEAN_PATH="" lean "${opts[@]}" --run "$TMP/Dual.lean" \
  "$LOCAL/AegisPlacesV1.olean" "$OBJ/New/Determinant/Twist/LongForms.olean"
LEAN_PATH="$OBJ:$LIBS" lean "${opts[@]}" --run "$TMP/ExternalBind.lean" \
  "$SLICE/AegisRHClosure.olean"
LEAN_PATH="$OBJ:$LIBS" lean "${opts[@]}" "$TMP/ExternalTypes.lean"
```

[ExternalBind.log](ExternalBind.log) compares declarations in a fresh import of Mathlib and the six library roots with the checked slice. [ExternalTypes.log](ExternalTypes.log) lists the external terms in [INTERFACE.tsv](INTERFACE.tsv) in the same order. The transitive dependence on these inputs is substantial. Neither graph traversal nor axiom counting is a test for the mathematical equivalence of arbitrary statements.

## Additional arithmetic comparison

```bash
(cd "$TMP"
 export LEAN_PATH="$TMP:$LOCAL:$OBJ:$LIBS"
 lean "${opts[@]}" -o AegisRelativeCostV1.olean AegisRelativeCostV1.lean
 leanchecker -v AegisRelativeCostV1)
```

See [the comparison](AegisRelativeCostV1.lean.in), [compiler output](AegisRelativeCostV1.log) and [modular checker](AegisRelativeCostV1.check.log). This optional application compares two upper bounds for the same signed quantity. It is not a relative error estimate for a prime counting function.

## Primitive character check

With the compiled extensions on `LEAN_PATH` run `python3 -I primitive_check.py "$H" "$F" "$TMP/grh"`, where `F` is the original git checkout. The last directory must be absent. The script reads the statement from the pinned Git object, then follows the proof term of the separately declared result. No such check changes the original problem file.

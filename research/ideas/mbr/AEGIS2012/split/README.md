# AEGIS Ω · Separate dimensions for one signed sum

[Lean theorem](proof/AegisSplitRiemannV1.lean#L42) · [Mathematical argument in BHS](BOUND.md) · [Checks](KERNEL.log) · [Source and object digests](OBJECTS.tsv)

```lean
theorem AegisOmega.split_riemannHypothesis : _root_.RiemannHypothesis := by
  exact AegisOmega.Discrete.Lift.rh_of_samples AegisOmega.Discrete.Lift.split_samples
```

Local verification applies to this declaration. [UseSplit](audit/UseSplit.lean.in)
checks the owner and exact type, rejects a bare implication and applies the result to
the expanded Mathlib statement. The official problem file is untouched.

## Arithmetic change since [20ecb85c](https://github.com/Aegis-Omega/formal-conjectures/commit/20ecb85c400f0467e19be1fdb261925180771b9f)

[Separate dimensions](proof/AegisSplitScaleV1.lean) for prime windows and sparse places
give [one admissible datum](proof/AegisSplitIntegerV1.lean) for both constructions.
The signed cost $275fa(\log b)^{7/6}$ comes from the [previous estimate](../dense/BOUND.md).
For each fixed admissible parameter and each $C>13\sqrt{22}/3$, the new
[one-sided estimate](proof/AegisSplitBoundV1.lean) holds for all sufficiently large real $x$.

$$
xR_{d,q}(x) \le \sqrt{x}\exp(C\sqrt{\log x\log\log x}).
$$

The threshold may depend on the parameter and on $C$. The proof uses $C=21$
and then $x=k^4+1$ for the [existing discrete criterion](../../AegisMeshV1.lean).
The [separate comparison](proof/AegisSplitGapV1.lean) proves that at this same scale
no single dimension can meet the old sufficient condition. Its factor 65,000
compares logarithms of auxiliary scales only.

The argument uses substantial arithmetic and geometric machinery from Levent
Alpöge's proof in [Anthropic's readable edition](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
See [attribution and Apache 2.0](../../AEGIS1912/upstream) and the headers of the
adapted files. No external final RH, GRH or ERH theorem occurs on this proof path.
The argument makes no claim to an independent proof of the separate Weil or Type II estimates.

## Local verification and reuse

The build uses Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
All eleven new files passed `lean --trust=0` and `leanchecker -v` individually.
The root uses ten. The comparison and its old scale import are checked separately.
The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

* [DeltaSplit](audit/DeltaSplit.lean.in) follows types, proof bodies and inductive links.
  Of 218,163 previously filtered declarations, 218,119 occur in the proof and match
  their originals. The remaining 44 are outside its dependency graph. The 346
  declarations checked against this base include reused work from the prior delta.
  The root depends on 218,465 declarations in total.
* [BindSplit](audit/BindSplit.lean.in) compared 218,076 shared declarations with
  a separate reference containing Mathlib and six non-AEGIS roots. It matched
  all 52,533 dependencies of the target definition. Seven automatically generated
  equations or congruences have different owning modules within the external
  imports. Their expressions matched. There are 389 local declarations.
* [trace.py](trace.py) checks the graph independently using the earlier graph and
  exported additional edges. It checks that the 751 direct inputs from Lib/New
  have no path back to an AEGIS declaration or the RH definition. A modified
  in-memory copy with a false edge to RH must fail this test. The auxiliary
  comparison lies outside the root. Paths show usage in this proof.
* Both leanchecker and Lean4Lean accepted the 346-declaration increment on the
  filtered base. Lean4Lean made 340 additions and checked the generated constructors
  and recursor. No full `leanchecker --fresh` of this new root is claimed.
  The [lineage](LINEAGE.json) binds the evidence and a negative control.

## Reproduce in a new directory

Run from the fork root. Use the [pinned source archive](../../AEGIS1912/PINS.json)
or the supplied 796-file subset for `ARCHIVE`. Python 3.11+, Git and tar are
needed for the offline source step. No Git refs or files in the checkout change.

```bash
set -euo pipefail
m="$PWD/research/ideas/mbr"
p="$m/AEGIS2012/split"
w="$(mktemp -d)"
(cd "$p" && sha256sum --quiet -c SHA256SUMS)
python3 -I "$m/AEGIS1912/restore.py" "$ARCHIVE" "$w/base"
python3 -I "$p/replay.py" --ports "$w/base/src" --out "$w/source" --with-gap
```

The parent loader checks source overlays and pinning. The new loader keeps the
840 project modules required by this root. With `--with-gap` it keeps two more.
Unneeded sources, including the prior terminal, go to `excluded/`.
The command below checks the supplied cache, then compiles a new consumer.

```bash
export F="$PWD"
python3 -I "$p/replay.py" --ports "$w/base/src" --out "$w/test" --checkout "$F" \
  --external "$BASE796" --overlay "$DELTA14" --local "$LOCAL" \
  --extensions "$LOCAL" --split "$LOCAL" --with-gap --execute
```

`BASE796` supplies 782 unchanged external objects, `DELTA14` supplies the 14
replacements, and `LOCAL` contains the 46 local objects for the two targets.
Omit `--split "$LOCAL"` to build the eleven new modules. Omitting all cache
arguments with `--execute` requests an expensive build from source. Without
`--execute` the script never compiles proofs. It checks object hashes also after
building. A different binary is a provenance failure, separate from a type error.

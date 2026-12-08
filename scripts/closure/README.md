# Closure resolver and gate

One module, one home: every header `import` of every tracked `.lean` file must resolve to exactly
one source in the context the replay workflows actually build it in.

```
python3 scripts/closure/resolve_closure.py gate                       # cheap, no Lean
python3 scripts/closure/resolve_closure.py verify-bases --aegis CLONE # pinned AEGIS manifests
python3 scripts/closure/resolve_closure.py closure ROOT --out DIR [--generated-dir G] [--aegis CLONE]
lake env python3 scripts/closure/build_closure.py build DIR -j 3 [--select RE] [--shard I/N]
lake env python3 scripts/closure/build_closure.py audit DIR
lake env python3 scripts/closure/build_closure.py check DIR MODULE   # leanchecker --fresh
lake env python3 scripts/closure/build_closure.py check DIR --select RE --shard I/N -j J   # leanchecker per module, no --fresh
bash scripts/closure/krein_replay.sh prepare CLONE OUT                # Krein 2199-cell sources
```

Resolution of an import `X` from file `F` (configured in `sources.json`):

1. external package roots (Mathlib, the Li provider, ...) are left to Lake;
2. adapters and generator patterns (`RHKreinCellBatchNNNN`, cell 15, L105 batches);
3. a dotted name that is a tracked path;
4. a flat name in `F`'s build context: its overlay stack (e.g. PR606 `Compat > Source`) or its
   `search` list (`@self`, `AEGISOverlay`), then the pinned AEGIS base of that context
   (`bases/<sha>.json`, verified against the clone by `verify-bases`);
5. otherwise the stem must be unique in the tree and the `.lean.src`/`.lean.txt`/archive carriers,
   compared modulo the Apache licence header.

Checkpoint directories can be given their own scope (`scoped` in `sources.json`): extra search
directories, zip archives of their generated sources, or a `generated.sha256` manifest naming the
modules a declared generator re-creates.

`known_unresolved` lists the imports that are still open, each with its exact importers and the
reason. The gate does not fail on them but prints the count. It fails on a new one, and on an entry
that no longer applies (`STALE_KNOWN`).

Errors: `UNRESOLVED`, `AMBIGUOUS` (same stem, different content, no context to decide),
`ADAPTER_MISSING`, `GENERATOR_MISSING`, and any alias spelling not listed in `allowed_aliases`.
Allowed aliases (the same `AEGISOverlay/X.lean` imported both as `X` and as `AEGISOverlay.X`) are
listed in `allowed_aliases`; `closure` rewrites both spellings to the dotted name, so one olean is built.

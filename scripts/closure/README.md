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

Errors: `UNRESOLVED`, `AMBIGUOUS` (same stem, different content, no context to decide),
`ADAPTER_MISSING`, `GENERATOR_MISSING`, and any alias spelling not listed in `allowed_aliases`.
The only allowed alias today is `AEGISOverlay.RHKreinExplicitCorrectionV1` also imported as
`RHKreinExplicitCorrectionV1`; `closure` rewrites both to the dotted name, so one olean is built.

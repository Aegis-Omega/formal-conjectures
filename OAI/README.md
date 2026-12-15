# Vendored OpenAI formalization

The files under `OAI/` are copied unchanged from
[openai/math](https://github.com/openai/math) at commit
`0a7d702ba75db81ba09de7600adeefcd637588c1`, directory `lean/OAI`.
They are licensed under the Apache License, Version 2.0 (see `LICENSE` in this directory).

Only the import closure of `OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures`
is included: 1081 modules, which depend only on Lean 4.34.1 and Mathlib `v4.34.1`.

`FormalConjectures/Millennium/RiemannHypothesis.lean` uses
`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` to prove Mathlib's
`RiemannHypothesis`. The proof is OpenAI's work, not a contribution of this fork.

Independent replay before vendoring: all 1081 modules compiled with `lean --trust=0`,
`leanchecker` passed on every module, and `#print axioms` for the RH, GRH and ERH theorems
reports only `propext`, `Classical.choice` and `Quot.sound`.

## Local change: module syntax

84 files in the import closure of `OAI.NumberTheory.ExtendedRiemannHypothesis.Main` were not
`module` files upstream. A `module` such as `FormalConjectures.Millennium.RiemannHypothesis`
cannot import them, so they were converted mechanically: `module` before the imports, each
`import` made `public import`, and `@[expose] public section` after the imports. Their
declarations and proofs are unchanged. All 84 converted modules pass `leanchecker`.

# Route gap checks (v1) — both remaining goals reduce to the Weil sign

Status: seven small Lean modules, compiled locally with
`lean --trust=0 -DwarningAsError=true` and checked with `leanchecker <Module>`
(both rc=0; leanchecker prints nothing on success). `#print axioms` reports only
`propext`, `Classical.choice`, `Quot.sound` (see `logs/`).

**This does not prove RH and does not close the 13/8 window.** It records, in
Lean, that each of the two current routes still needs control of the signed
prime term; neither remaining goal is weaker than the Weil sign it is meant to
deliver.

## RHFineGoalIsWeilSignV1.lean (fine-partition route, pin 0663bb96)

- `remaining_goal_iff`: given the Gram expansion
  `Re W = (∑ i, ∑ j, B (gs i) (gs j)).re`, the remaining goal
  `actualMixedDefect n gs ≤ (5671/3200) * ∑ energy` is *equivalent* to
  `Re W ≤ ∑ i, (Re B ii + (5671/3200) * energy i)`.
- `remaining_goal_implies_weil_sign`: with the diagonal bounds
  `Re B ii + (5671/3200) * energy i ≤ 0`, the goal gives `Re W ≤ 0`.

So the goal is the Weil sign plus diagonal slack, not an independent lemma.
(The uniform version is already refuted on the branch by `not_uniformFineMixedBudget`.)

Imports only `AEGISOverlay.RHActualUniversalFineGramV1` from the pin build.

## RHCanonicalRouteGapV1.lean (canonical macro route)

- `canonical_weil_upper`: `Re W ≤ P + N + (24/7) E − R`
  (= `canonical_macro_arithmetic_upper_bound d`).
- `canonical_route_closes_if`: `P + N + (24/7) E ≤ R → Re W ≤ 0`.
- `canonical_route_with_proven_reserve`: with the proven reserve
  `R ≥ (1/10) E`, it suffices that `P + N ≤ −(233/70) E`.
- `far_price_over_margin`: `(24/7)/(1/10) = 240/7`, i.e. the far price is
  34.3× the proven diagonal margin.

### Provenance of the imported canonical modules

`RHCanonicalFarSignedBoundV1` and `RHCanonicalBlockBudgetV1` are **not** on this
branch. They come from the recovered bundle
`AEGIS-window-canonical-and-l138-20261129` (canon.zip, sha256
`320eb4511d7f85adb7121c5e3ee817f468c2003fddbe6292914c4ad35e82812b`), whose
`replay/replay-receipt.json` reports 267/267 modules, none failed, source head
`0663bb96`. Source sha256:

- `RHCanonicalFarSignedBoundV1.lean` `59a3b9335d25df3546add56601da519b36b830a73e10d3b450a3933a097ea264`
- `RHCanonicalBlockBudgetV1.lean` `89a5ab022ce4fc598c2a1cf771e89997ff99aa06b31a9486a836f5c1bf88d085`
- `RHCanonicalNearArchBudgetV1.lean` `0756c9772a5fb1b97ac562d594ce1736c122fb2b55ec5e5124c393b12595da20`

This module was compiled against that bundle's `replay/oleans` (prepended to
the pin `LEAN_PATH`), not against oleans rebuilt here from source. Its result
is therefore only as strong as that bundle's replay.

## RHCanonicalNearPriceV1.lean (canonical route after the near bound)

Uses the exact path identity `N + PR + Rend = 2R` from
`RHCanonicalNearArchBudgetV1` (same recovered bundle; compiled against its
`replay/oleans`). `PR`/`PE` = near pair reserve/energy, `Rend` = the two
endpoint diagonal reserves, `F` = far Archimedean sum.

- `weil_eq_pair_form` (exact): `Re W = P + F + R − Rend − PR`.
- `weil_upper_after_near`: `Re W ≤ P + (24/7)E + R − Rend − PE/200`.
- `route_closes_if`: `P + (24/7)E + R ≤ Rend + PE/200 → Re W ≤ 0`.
- `route_condition_prime_price`: with `R ≥ E/10`, that condition forces
  `P ≤ Rend + PE/200 − (247/70)E`.

The near term consumes twice the diagonal reserve, so after substitution `R`
enters with a plus sign; the only positive capacity left is `Rend + PE/200`.

## RHCanonicalPrimePayV1.lean (the route condition is a pure prime bound)

Bounds the two positive capacities left by `RHCanonicalNearPriceV1`:

- `energy_add_le`: `energy(u+v) ≤ 2·energy u + 2·energy v`.
- `near_pair_energy_le`: `PE ≤ 4E` (path degree ≤ 2).
- `endpoint_reserve_le`: `Rend ≤ R` when there are at least two macros
  (`1 ≤ n/64`), since every macro reserve is ≥ 0.
- `route_condition_forces_prime_bound`: with at least two macros, the route
  condition forces `P ≤ −(1193/350)·E ≈ −3.41·E`.

So the Archimedean side gives no help: the signed prime term alone must pay
about 3.41 times the macro energy. The one-macro case (`Rend = 2R`) is
treated separately in `RHCanonicalOneMacroV1`.

## RHCanonicalOneMacroV1.lean (the one-macro case, `d.n / 64 = 0`)

Covers the case left out of `RHCanonicalPrimePayV1` (fewer than 64 fine
atoms). There are no near or far pairs, so:

- `one_macro_weil_eq` (exact): `Re W = P − R`.
- `one_macro_weil_sign_iff`: `Re W ≤ 0 ↔ P ≤ R`.
- `one_macro_sign_of_prime`: with `R ≥ E/10`, `P ≤ E/10` suffices.

With one macro the condition is still exactly the Weil sign, but the prime
term may be positive up to `E/10`; with two or more macros the route needs
`P ≤ −(1193/350)E`. The extra cost comes from the macro–macro interactions.

## RHCanonicalRouteLossV1.lean (route condition = Weil sign + loss)

The route replaces `F` by `(24/7)E` and `PR` by `PE/200`. With
`loss = ((24/7)E − F) + (PR − PE/200)`:

- `routeLoss_nonneg`: `loss ≥ 0`.
- `route_condition_iff`: the route condition holds exactly when
  `Re W + loss ≤ 0`.
- `route_condition_needs_margin`: the route condition implies
  `Re W ≤ −loss`.

So, like the fine route, the canonical route is the Weil sign with a margin,
never weaker than it.

## RHCanonicalSmallWindowV1.lean (the canonical route fails on small windows)

Main theorem `canonical_route_fails_small_window`: for `1/8 ≤ L`,
`2L < log 3` and `g ≠ 0`, the canonical route condition
`P + (24/7)E + R ≤ Rend + PE/200` is false.

- `prime_sum_eq`: for `2L < log 3` only `m = 2` survives, so
  `P = log 2 · Re (F 2 + F (1/2) / 2)` with `F` the autocorrelation of `g`.
- `autocorr_norm_le`: `‖F x‖ ≤ (1/x + 1)/2 · energy g` (pointwise AM–GM and
  `∫ |g(xy)|² dy = x⁻¹ ∫ |g|²`), hence `P ≥ −(3/2) log 2 · energy g`.
- `energy_le_two_macroEnergy`: every point lies in at most two macro supports,
  so `energy g ≤ 2E`.
- `two_macros`: `L ≥ 1/8` forces at least 65 fine atoms, so `1 ≤ n/64`.
- With `RHCanonicalPrimePayV1` (`P ≤ −(1193/350)E`) and `3 log 2 < 1193/350`,
  `E ≤ 0`, so `g = 0`.

This refutes only the canonical route on these windows, not the Weil sign.

### Relation to the Arb windows (conventions differ)

Here `L` is the **half-width**: the log support is `[−L, L]`, length `2L`.
In the Arb receipts of `research/rh/aegis_source_0c1477f/research/feshbach_arb_v2/`
(`L1.2 … L1.8`), `L` is the **length**: the L = 1.8 receipt claims
`Q(G) ≥ 4e-17 ‖G‖²` for moment-zero `G` in `L²[0, 1.8]`.

- The refuted range, half-width `1/8 ≤ L < (log 3)/2 ≈ 0.549`, is length
  `0.25 … 1.099`, inside the Arb range (length ≤ 1.8, half-width ≤ 0.9).
- On these windows the Weil sign comes from the Krein/Feshbach route instead.
  Per `research/rh/krein_ring_v1/README.md` (not re-checked here), the kernel
  runs cover L = 4/5 and L = 21/20; the rest up to length 1.8 is Arb only.
- The Arb receipts are `INTERVAL_CERTIFIED_NOT_LEAN`. They list as not machine
  checked: the CvS matrix being the restricted Weil form, the hat Krein
  pairing, and the Feshbach inequality with the order-8 tail bound. Their Lean
  port is item 7 of `krein_ring_v1/README.md` and is still open.
- So the canonical route could only matter above length 1.8 (half-width
  > 0.9). The numerical P/E scan (half-width up to 3.5, not committed) gets
  near the required −3.41 only around half-width 3; that scan checks only the
  necessary condition on `P` and did not converge.

## Reproduce

```bash
# fine route: LEAN_PATH = pin build (AEGISOverlay) + Mathlib
lean --trust=0 -DwarningAsError=true RHFineGoalIsWeilSignV1.lean -o RHFineGoalIsWeilSignV1.olean
leanchecker RHFineGoalIsWeilSignV1   # with the .olean's dir on LEAN_PATH
# canonical route: LEAN_PATH = <bundle>/replay/oleans : pin build : Mathlib
lean --trust=0 -DwarningAsError=true RHCanonicalRouteGapV1.lean -o RHCanonicalRouteGapV1.olean
leanchecker RHCanonicalRouteGapV1
lean --trust=0 -DwarningAsError=true RHCanonicalNearPriceV1.lean -o RHCanonicalNearPriceV1.olean
leanchecker RHCanonicalNearPriceV1
lean --trust=0 -DwarningAsError=true RHCanonicalPrimePayV1.lean -o RHCanonicalPrimePayV1.olean
leanchecker RHCanonicalPrimePayV1
lean --trust=0 -DwarningAsError=true RHCanonicalOneMacroV1.lean -o RHCanonicalOneMacroV1.olean
leanchecker RHCanonicalOneMacroV1
lean --trust=0 -DwarningAsError=true RHCanonicalRouteLossV1.lean -o RHCanonicalRouteLossV1.olean
leanchecker RHCanonicalRouteLossV1
lean --trust=0 -DwarningAsError=true RHCanonicalSmallWindowV1.lean -o RHCanonicalSmallWindowV1.olean
leanchecker RHCanonicalSmallWindowV1
```

Toolchain: Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

Note (2026-12-08): the Apache copyright header (16 lines) was prepended to each `.lean` file
for the repository copyright check. Nothing else changed. Line numbers in `logs/` refer to the
sources without the header.

# RH lab: handoff and operating protocol

Save file for the next session. Read it first; update §5 at the end of every session.
Historical handoff updated for source activity through 2026-11-05. Live HEAD must be read from PR #92; this file is not an immutable-current-head receipt.

## 1. Where things are

* PR #92 (draft, never merge) on Aegis-Omega/formal-conjectures (MCP owner `tarikskalic33`,
  repo `formal-conjectures`), branch `fix/rh-live-evidence-provenance-20261024`.
* `research/rh/aegis_math/`: `AegisMathCoreV1.lean` (aliases; compiled and axiom-audited in
  `rh-cvs-window-l65-source.yml`), `CATALOG.json` (22 entries, one evidence kind each),
  `INDEX.tsv` (203 kernel-checked theorems), `catalog.py` (verifies both; run from the repo root).
* `research/rh/checkpoints/20261101_lambda_lab_s1/`: the λ_a lab (`qwhp.py`, `hpscan.py`, `s2.py`,
  `certify.py`, `CERTIFIED.txt`, README with all tables).
* Windows: `research/rh/checkpoints/20261031_window_l118/`; build DAG in
  `research/rh/checkpoints/20261020_row_budget_bridge/window_l65_source/` (`plan.py`, `build.py`, `audit.py`).
* Historical all-green checkpoint: `777d7d88` (windows run 41362109721). Later source commits exist and have their own CI runs; historical GREEN must never be projected onto a newer SHA.
* Latest source head checked before this handoff update: `e017d2aa916ecfd0db112a3a40bdc6200edb881c` (PR #92). The current live HEAD may differ after any subsequent commit. This head adds the conditional `rh_iff_remaining_windows_actual_sharp_signed_budget` to the existing stronger `RHWindowL118ActualFineGramJoinV1.lean` without asserting universal RH. Source blob at that head: `240fc3927bfa0a7fad540427843b3454d39add02`; source-graph run `42048897477` SUCCESS, moment-killer run `42048897294` SUCCESS; CvS full source run `42048897448` was PENDING at inspection. No exact-head kernel PASS for the new theorem has been observed.

## 2. Mathematics

* Kernel-checked: `AegisMath.Windows.rh_iff_windows_above_eleven_sixteenths`
  (RH ⇔ ∀ L > 11/16, `WindowArithmeticNonpositiveV1 L`); every window L ≤ 11/16 is proved.
  Obstructions: no common positive width; the uniform fine mixed budget is unsatisfiable; an extra
  Mellin zero blocks translate approximation; von Mangoldt weights do not give operator positivity.
  Moment-killer: every two-moment-zero packet is (1/4 − ∂²)ψ.
* Certified (arb): λ0_a ≤ 7.7e-10, 1.9e-18, 5.0e-23, 4.2e-26 at a = 3/4, 1, 5/4, 3/2.
* Numerical: λ_a ≈ exp(−4π e^{2a}); the lowest eigenvalue is simple and even for a ≤ 11/16.
* Consequence: a family budget constant must decay like λ0_a in the spread (≤ 8.45e-26 at a = 3/2),
  and each further window costs about 4π e^{2a}/ln 10 digits. The window/budget route needs a new
  idea; more computation alone does not close it.

## 3. Routes with a verifier (ranked)

1. Certified simple-even (the CCM hypothesis, arXiv 2511.22755): rigorous lower bounds for the
   second eigenvalue (Temple or Lehmann–Goerisch) on the even and odd blocks in arb, for a up to
   11/16 and beyond. Verifier: arb. Bounded.
2. Lean proof of the localization criterion (Yoshida; Suzuki arXiv 2606.09096, Thm 1.3):
   RH ⇔ λ_a ≥ 0 for all a, as a blueprint of small lemmas joined to `Criterion.final_sign_iff_rh`.
   Verifier: Lean kernel. Large; split into lemmas.
3. Replay external claims before cataloging them: the Codex sinc transfer through
   `CvSAtomInversionV1.atom_sum`, its Lévy-decomposition domain remark, the inputs of the historical
   Coq globalization chain, the paid resonance at log 5. Until replayed they are `external_claim`.

None of these is known to close RH. Each one ends in checked artifacts or recorded dead ends.

## 4. Operating protocol

Fused from Anthropic's practice for long-running agents (progress file, one item per session, git
checkpoints, verify before claiming, subagents only for isolated work), OpenAI's ExecPlans and
AGENTS.md (a living plan in the repo) and the Erdős lesson (search the literature before claiming
novelty), DeepMind's AlphaProof and AlphaEvolve (search only against an automatic verifier), and Lean
blueprints (Buzzard, Tao; the Equational Theories Project: many small verified tasks).

1. One cycle = one queue item, one verifier (Lean kernel, arb, or a reproducible script), one token
   budget. It ends with a kernel-checked file, a certified number, or a dead end recorded in
   `CATALOG.json`. No report without an artifact.
2. Literature check (alphaXiv, arXiv) before calling anything new.
3. Evidence kinds are never promoted (the catalog rule).
4. Agents only when the user asks, one per independent verifiable item. Stop after two cycles
   without an artifact.
5. The weekly limit is the binding constraint: a new session per item, short replies, no polling,
   no scheduled check-ins unless asked.

## 5. Queue

* Q0: ensure `.github/workflows/rh-cvs-window-l65-source.yml` compiles the existing `RHWindowL118ActualFineGramJoinV1` root and `audit.py` REQUIRES its `rh_iff_remaining_windows_actual_sharp_signed_budget` `#print axioms` result. The workflow must compare the checked-out Git HEAD with the triggering PR head SHA and preserve the actual source hashes in the receipt. A queued, pending or running workflow is not a source-level PASS.
* Q1: inspect fresh exact-head CI jobs and the first failing compile log if any. Fix only the actual failed import/type/check while retaining the old passing checkpoints and without weakening any proposition or audit.
* Q2: search actual existing source/archives for a producer of the remaining-window signed Gram certificate (or an independent sufficient RH route) before adding any theorem. The stronger existing L118 full-signed-Gram join must not be duplicated.
* Q3: when Codex pushes, inspect only its diff and classify candidate-only claims until source-bound replay. The spectral simple-even lower-bound experiment at a=0.3 remains a separate bounded research track.
* Blocked on the user: Pages; stale red branches (tag, then delete); the Claude GitHub App;
  the leftover branch `ops/archive-red-branches-20261101`; approval of the #95 bot run.

* Q4 (2026-11-05 Gate-II exact check): source `research/rh/checkpoints/20261103_signed_schur_reuse/exact_signed_counterexample.py` at commit `0390796a74e1814b4e34306777ad1ce13cbedba6`, blob `5fdecf5e1bc3b6d9093c5be75183cf67a8a819d7`, was executed locally with Python/Fraction and had matching Git blob. Four alpha cases PASS for whole-matrix Schur congruence, 3 source-basis changes per case, positive lower reserve, and a deliberate double-debit negative control. Scope: standalone rational signed Gram, NOT actual Weil operator or a Lean kernel proof. No additional GitHub Actions run was spawned ([skip ci]).
* Q5 (external review, not promoted): Desogus `The Three Gates` arXiv:2609.20367v3/V4 claims the physical odd Weil operator Gate-II induction. rStation post 21 (2026-10-18) presents an un-replayed certified theta trial at k=7, conditional on identifying its true physical collar ground. Independently checked only the elementary physical polar versus odd-constant overlap (L2 distance ~0.0207382), the published e_w versus constant overlap (~0.0192702), and the conditional scalar inequality 2.30*(1.90-2.37/4)^2=3.931979375>2.16. These are NUMERICAL/EXTERNAL_CLAIM, not a verified counterexample. The next high-value proof is the exact physical identification of the collar source ground and independent replay of the theta energy certificate; do not import an external RH claim as an axiom.

* Q6 (2026-11-05 exhaustive PR #1..#95 FILE DIFF inventory): GitHub /pulls?state=all&per_page=100 returned 95 PRs numbered exactly 1 through 95 (75 closed, 20 open; 12 merged); the file-level patch sets of all 95 PRs were reviewed, including closed drafts, not only titles. This is a *PR-diff inventory*, NOT a proof-term or all-historical-Git-object census. Source candidates, exact SHA and independently checked workflow results:
  * PR #7 `e9c3bff76e3babe21363fe9b5062dadd55b373b3` `AegisRH/fixed_window_true_matrix_arb.py`: REAL finite Weil matrix interval certificates at R=pi and R=2pi; GitHub Actions `35850758202` SUCCESS, job `107147603801`. Receipt `all_shifted_certificates_pass=true`, `all_unshifted_interval_ldlt_pass=false`. At R=pi, shifted pass for N={3,4,5,6,8,10,12,16,20,24,32,40,48,64}; unshifted `verified=true` only through N=10, then `verified=false` for N>=12. At R=2pi, shifted pass for N={8,16,24,32}; unshifted `verified=true` only at N=8. An `unshifted_verified=false` means CERTIFICATION FAILED, not mathematical negative definiteness; finite N only and `all_N_certified=false`, `rh_proven=false`. `FormalConjecturesUtil/FixedWindowLimitBridge.lean` proves conditional cofinal limits and pi-window quantifier transport, NOT all-N positivity.
  * PR #12 `069400c0593d1577a420beb55f68b231713f2961` `RHSmallWindowProducerV1.windowArithmeticNonpositive_one_over_64_v1`: source-actual Weil sign for L=1/64 (and L=1/128); dedicated run `37718269813`, job `113119727068`, SUCCESS with standard-axiom `#print axioms`.
  * PR #54 `df9a1e51e99ea953c100c932e37ea3e4894ebb21` `RHKreinM8FiniteWindowV1.correctionSymbol_eighth_le_finiteWindow`: interval derivative majorant, NOT Weil-form sign; run `37677757783`, job `112985538244`, SUCCESS.
  * PR #78 `bc6db2d931a5df23889393abe825f6bbc9b0d534`: archived L105 conditional global-window criterion `L<21/40`; current-head consolidated run `38122837704` FAILED. Do NOT promote this PR-head to exact-head kernel PASS from source-only statements or earlier receipts; recover stronger archived source cert and the first actual failure if needed.
  * PR #86 `96c361c18b9f5a4c20d04e31cf7a04b04029cc8e`: actual finite Weil Gram decomposition, `RHFiniteActualGramJoinV1`, cofinal replay `38602296215` SUCCESS. The theorem retains all actual off-diagonal Gram entries; no universal sign.
  * PR #88 `aacdd511877e3e725dbee05b1167ee38b681ab31`: fine partition, actual sign/Schur and 183 historical PR721 source intake; exact-head cofinal run `38799949777` SUCCESS, 311 sources; `UNIVERSAL_CLOSURE_NOT_ACHIEVED`.
  * PR #92 active branch (read live head before any further mutation): `RHWindowL118ExhaustionV1.window_le_eleven_sixteenths` states `WindowArithmeticNonpositiveV1 L` for ALL `L<=11/16`, from CvS L=11/8; `RHWindowL118ActualFineGramJoinV1` consumes it to certify the exact full signed Gram on that window. Earlier cofinal run `42051019025` at `1dc607c64c35075c69c39ea0e179c1b58153115e` succeeded but official RH root `RiemannHypothesis.riemannHypothesis` retains `sorryAx`. Do NOT project previous success to a newer `[skip ci]` SHA. Current L118 standalone source compilation/audit remains unverified until the corresponding CvS run completes successfully.
  * Scope/order: local physical Weil sign for all packets with L<=11/16 is stronger than earlier L<=21/40 and L<=1/64, but PR #7's finite-N certificates at R=pi,2pi are a DIFFERENT numerical statement, not proof of infinite-dimensional sign there. PR #54's M8 bound is also different. No source-bound unconditional producer for `∀ L>11/16`, `GlobalPrimeArchDomination`, or `UniversalActualCvSCofinalApproximation` was identified by this PR-diff inventory. It must not be inferred nonexistent elsewhere or replaced by a restated RH equivalence.
  * Next mathematical execution: independently replay the PR #7 unshifted versus shifted finite certificates and check whether its explicit truncation error plus certified eigenvalue gap yields a valid cofinal same-packet convergence theorem. If not, turn to source-exact cross-window signed Gram/Mellin/Schur producers, preserving the existing L118 theorem and no-go obstructions. Require Lean kernel & `#print axioms` for any claimed universal transfer.

* Q7 (2026-12-22, PR #104, branch `claude/quirky-babbage-cnneem`, head `9cebd9252166934bad7ddddfb242ab1f144b5729`): external Q20 term probe, evidence kind `lean_kernel`, scope below. Not promoted.
  * Official `FormalConjectures/Millennium/RiemannHypothesis.lean` is back at upstream blob `d61564428c03040e5d0161bc03721333dabdea19` (still `sorry`; `adf08296`). Its own gate records `OFFICIAL_RH_PLACEHOLDER` / `TARGET_SOURCE_INVALID`, which is expected.
  * `scripts/rh_official_target_gate.py` external mode with `scripts/rh_external_term_probe.sh` (`1ee9ddfa`) decides `direct-target` and `replay`. It requires the upstream blob, `example : _root_.RiemannHypothesis := AegisOmega.fixed_riemannHypothesis` from module `FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1`, a `run_cmd` check of the exact type and owning modules, `#print axioms` within `propext`, `Classical.choice`, `Quot.sound`, and a `leanchecker` replay. The receipt keeps `rh_proven_unconditionally = None`.
  * CI at `9cebd925`: 65 success, 7 skipped, 0 failed. `direct-target` job `157446356797` and `replay` job `157446501879` both print `RH_EXTERNAL_TERM_TYPE_AND_OWNER=PASS`, `'AegisOmega.fixed_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]` and `RH_EXTERNAL_TERM_DISPOSITION=EXTERNAL_RH_TERM_KERNEL_AND_AXIOM_PASS`. `Build project`, `Test scripts` and `cofinal-actual-schur` (job `157453347145`) succeed; the user's `9cebd925` rebinds the 855 Q20 modules on both pins and restores local `open Classical` scopes.
  * Mathematical scope (source reading, not a separate kernel check): `rh_of_samples` and `zero_exclusion` (AegisMeshV1) are a classical Landau-type reduction, with a one-sided bound on the nonnegative-weight remainder `New.primeRemainder` and a chosen quadratic twist. The RH-strength input is `all_real` (AegisFibreFeeRealV1), from the `New/Reduction` and `Lib` tree, which is Levent Alpöge's argument (readable edition, Anthropic, PBC; 796 of 854 modules). This is a kernel replay of that method in this fork, NOT an independent AEGIS/MBR proof and NOT a peer review of it. No in-repo producer of `all_real` without `New.Reduction.*` was found.
  * Next: independent human review of the Alpöge argument is outside CI. Any independent route must replace `all_real` (or `Corners (volume d 18480) β`) without importing `New.Reduction.*`.

* Q8 (2026-12-26, PR #104, branch `claude/quirky-babbage-cnneem`, head `e261b7f524bf06db42c8593c5c9ecec54da642f5`, Q20 tree `fd104534872293de5ae3b330e44c299b69960cf4`): line-by-line source review of the 58 AEGIS modules (10,109 lines) in the module closure of `AegisOmega.fixed_riemannHypothesis`, plus a source-level constant-reachability check. Evidence kind of the review: human source reading; the kernel evidence remains Q7. Not promoted.
  * Review result: no error found, no RH-equivalent hypothesis, no `axiom`/`sorry`/`native_decide`/`opaque`/`implemented_by`/`extern`/`ofReduceBool` in the tree. Checked constants include 4·√20 ≈ 17.89 < 18 (`fixed_18`), 151 = 27 + 62·2, 57 = 27 + 4·15/2, 275·S ≤ M and κ ≤ 31.
  * Final term path (kernel `logs/export.log` / `graphcmp.log` in Drive bundle `AEGIS-104-Q20-08fddd4a-kernel.zip`): `fixed_riemannHypothesis` → `rh_of_samples` (Landau end, `no_zero_of_cap` in AegisObstructionV1) and `fixed_samples` → `fixed_power` → `fixed_18` → `fixed_envelope` → `FibreFee.vanishing_ratio` → `fixed_real` → {`all_real` → `fee_between` → `fee_integer` → `fee_witness` → {`fee_scaled` → `fee_places` → `signed_cost` → `rank_charge` → {`square_span`, `square_long`, `family_index`}, `cap_all` → `SplitFee.arithmetic_cap`}; `fixed_tail` → `FixedRegion.tail`}. Of AegisFibreBoundV1 only `fibre_above` is used.
  * The RH-strength bound enters only through `rank_charge`: the norm bound in `square_span` (via Alpöge's `chainSize_sub_le`) against the covolume lower bound `square_long`.
  * Reachability check (local script, not committed; 904 declarations of the bundle's `sources/`, every name occurrence counted as an edge, i.e. over-approximate; positive controls `fee_integer`, `fixed_real`, `rank_charge`, `square_span`, `fibre_above` are reached). NOT reached, hence not in the constant graph of the final term: `fibre_real`, `fibre_between`, `fibre_integer`, `fibre_witness`, `fibre_envelope`, `fibre_18`, `fibre_power` (AegisFibreReal/Integer/BoundV1) and `weighted_scaled`, `weighted_places`, `weighted_cost`, `weighted_balance`, `balance_of_cover` (AegisWeightedPrime/CostV1). None carries an attribute (`simp`, `instance`, …). This branch is a parallel, unused form of the same argument (constant 151). Also in the closure but conditional and unused: `price_at_fixed_scale` (hypothesis `balance`), `samples_of_nodes`, `rh_of_sparse` (hypothesis `SparsePrice`). This is a source-level graph, not a kernel export of all 219,773 constants.
  * Next: if the full kernel constant list is needed, export it from the 4.34.1 environment and diff it against this list.

* Q9 (2026-12-27, PR #104, branch `claude/quirky-babbage-cnneem`): 33φ fee and the Radix modules. Evidence kind of the 33φ result: `lean_kernel` (CI compile + `#print axioms`), scope below; Radix: CI pending at the time of writing. Not promoted.
  * 33φ, commit `ea731cbe` (with `b5d3c47c`, small-window `ELAN_TOOLCHAIN` fix), from Drive `AEGIS-Q20-33-2612.patch`, 7 AegisQ20 files: `liftRate = 9 + 3m²/x` (≤ 21; `liftRate_scaled`: liftRate·√x ≤ 12m for √x ≤ m ≤ 2√x), cover price C = log b + 2 log x₁ (`good_cover_at`, `square_cover_at`, rank loss 4/(b x₁²) via `adaptive_completion`/`adaptive_long`), `root_cost` normalizes by √x, so `fee_places` carries (18 + 2κ) and `fixed_real`/`fee_real`/`all_real`/`fee_integer` need c > 33φ instead of 57φ. Old APIs `square_long`, `two_log_square_cover`, `two_log_good_cover` are kept (derived). The RH statement and `rank_charge` are unchanged; `fixed_riemannHypothesis` uses it through `vanishing_ratio` (any δ > 0).
  * 33φ CI on `b5d3c47c`: every run success or skipped, none failed. direct-target 52007589915 and PR606 replay 52007590145 (4.34.1) success; cofinal 52007589977 (4.33.1) printed `Q20_CURRENT_SOURCE_SHA256=9aa62957…`, `Q20_COMPAT_SOURCE_SHA256=d66b7f4e…`, built the new `AegisFibreFeeV1`; `root_cost`, `fixed_real`, `vanishing_ratio`, `good_cover_at`, `square_cover_at`, `adaptive_long`, `liftRate_scaled` and `AegisOmega.fixed_riemannHypothesis` depend only on `[propext, Classical.choice, Quot.sound]`.
  * Radix, commit `bd3316ea`, from Drive `AEGIS-Q20-Radix-2612.patch` (sha256 `fdf9caf9…`, identical to `Q20-Radix.patch` in `AEGIS-Q20-Radix-2612.zip`; bundle built on Lean 4.34.1 / Mathlib d13f23b7, its `bind.log`: `TYPE AegisOmega.Radix.radix_riemannHypothesis : _root_.RiemannHypothesis`, `STATEMENT_EQUAL 52601 mismatch=0`, standard axioms, `CLOSED 219779`). Eight modules `AegisRadix{Pack,Scale,Fibre,Places,Integer,Gap,Real,Root}V1` in `FormalConjecturesUtil/AegisQ20`; changes from the patch: Lean module headers, and `A := (18 + 2·(31/4))·φ` in `integer_price` to match the 33φ `fee_scaled`. No existing Q20 module changed.
  * Radix route (source review, line by line): `radix_riemannHypothesis` → `rh_of_samples samples` → `power` → `signed_1300`: x·R(x) ≤ exp(4√(20·log x·log(1300·log x)))·√x → `signed` → `integer_price` → `fee_scaled` → `rank_charge`. The b-places come from Q20 `sparse_fibre` with the original `IsSparse` (no `IsWindowSparse`, no change to Alpöge's `NearPairs`, unlike Prism-61). Checked by hand: edge = 891/log 2 ≈ 1285.4 < 1300; l₀ s ≤ 81s ≤ 891y/log 2 + 1782; n = ⌈w/τ⌉ gives nτ ≤ w + τ and 20y ≤ nw; nⁿ(Cy)ⁿ ≤ e^{10y}; H² ≤ e^w; `charge` ≤ e^{6·budget}; e^{12·budget}(Cy)^13 = e^{4w+25τ}; `gap` with M = 7 pays 25τ + 1. The RH-strength input is still `rank_charge`.
  * Radix CI on `bd3316ea`: no failure; direct-target was cancelled by the next push, see Q10. Risk: cofinal builds `FormalConjecturesUtil` on 4.33.1 / Mathlib 0df444a3, where Radix was never compiled.
  * Pins now: Q20 source sha256 `595011008297dd039c14ffdda794abd5ca81970c59a69aeea7cabd6f9092d776`, compat `6e03503cc4b4ee2de779a184345c5eba5c5de0b34794338898a3192b53564a16`, 863 `.lean` files (`ci/lean-4.33.1/q20-support.sh`), Q20 git tree `fe20d8cf03986389bac41528b68e07de9c5462ac` (`rh-cofinal-actual-schur-v1.yml`). Any later AegisQ20 change must update all four.
  * Open: the degree-11 → 8 change in `fixed_real` (`AuditQ20.three_logs`) from the Codex session is not on GitHub or Drive yet. Merging it touches `AegisFixedRealV1` (with 33φ), probably Radix `cut_room`/`integer_price` (`cut 11`, `fits`), and the four pins. Prism-61 (Drive `AEGIS-Prism-61-2612.zip`) was reviewed, not added: Scale base, `IsWindowSparse` plus a `NearPairs` change inside the Alpöge machinery.

* Q10 (2026-12-27, PR #104, commits `22fc32f7` + `f29f5451`): Mark route and tail degree 11 -> 8. Evidence kind: `lean_kernel` (bundle logs and CI on `f29f5451`). Not promoted.
  * Source: Drive `AEGIS-Q20-Mark-2712.zip` (sha256 `9cca0d40…`), `patches/mark8.patch` (sha256 `ffa47670…`) applied unchanged on `c28d3f1d`; resulting repository tree `86742483…`, as the bundle states. 20 files, 16 Lean.
  * Degree 8: `AegisSixthHarmonicV1` proves the nonnegative polynomial 58 + 94 cos t + 49 cos 2t + 13 cos 3t + cos 6t = 32x⁶ − 48x⁴ + 52x³ + 116x² + 55x + 8 (x = cos t; SOS certificate over Q, rechecked here exactly). `AegisSeventhV1` gives the zero-free strip 1 − 1/l⁷ with |L′/L| ≤ 2l⁷ (weights 94·5 − 63 = 407 > 406 = 58·7); weaker than the classical region, not RH-strength. `AegisFixedTailV1` uses it instead of `FixedRegion.tenth`: `Tail P 8`; `fixed_real` / `vanishing_ratio` use (3 log x)^8 and (3 log x)^18; Radix uses `cut 8`, D^9, 21τ instead of 25τ, `gap … 6`.
  * Mark: `AegisMark{Annulus,Contact,Height,Local,Operator,Rank,Scale,Root}V1`, root `AegisOmega.Band.mark_riemannHypothesis := rh_of_samples Band.samples`, via `Band.signed` → `integer_price` → `price_at` → `fee_places` → `Band.rank_charge` → `New.Data.band_long`. Read line by line: Seventh, SixthHarmonic, Root and all changes to existing files. The six large Mark modules (~3,900 lines) only checked for imports and banned constructs; their correctness rests on the bundle's kernel logs.
  * Bundle evidence (4.34.1 / d13f23b7 and 4.33.1 / 0df444a3, identical `together.log`): Probe and Together rc 0; `fixed_riemannHypothesis`, `Radix.radix_riemannHypothesis`, `Band.mark_riemannHypothesis` each of type `RiemannHypothesis`, axioms `[propext, Classical.choice, Quot.sound]`. No Alpöge-derived module, `IsSparse` or `NearPairs` changed.
  * Graph map, Drive `AEGIS-Q20-Mark-graph-2712.zip`: `python3 -I map.py --check` passed here (220,295 declarations, 9,814,847 edges, masks {1: 438, 2: 50, 3: 2, 4: 43, 5: 3, 6: 193, 7: 219,566}). `fee_integer` only in Fixed; `FibreFee.rank_charge` in Radix and Fixed (via `adaptive_long` → `square_long_exact`); `Band.rank_charge` only in Mark; all three share `adaptive_completion` and `rh_of_samples`; `New.Data.square_long` appears only in the earlier Fixed graph. Graph check, not a Lean run.
  * Pins now: Q20 source sha256 `d91478c7926b55f5ea6fc8983060e45c609fab4dc5f2a7b1a66ad17a5ebe02dd`, `q20-source.patch` sha256 `f18afc3cf3ad80449a2514b63982cb9c0501b09035a2181dc16870dd4c454bb4`, compat `7b86faa4768f94a98b6e075947bf050e9b61743ff483a8b601abda7989b8c8d8`, 873 `.lean` files, Q20 tree `713490f31c6453008a48201798ba31cb083b44cd`; all recomputed here. Supersedes the pins in Q9.
  * The push of `22fc32f7` cancelled direct-target on `bd3316ea` (concurrency); the runs on `22fc32f7` cover Radix and Mark.
  * `f29f5451`: Build project on `22fc32f7` failed only on the `openClassical` style linter (`open scoped Classical` at AegisMarkLocalV1:69,312,476,534,615 and AegisMarkRankV1:345); added `set_option linter.style.openClassical false` at file level in those two files, no statement or proof change. Its push cancelled the runs still going on `22fc32f7`.
  * CI on `f29f5451`: every completed run success (27), none failed; CvS still running when written. Build project, direct-target 52085475576, PR606 replay 52085475865 (4.34.1) and cofinal 52085475578 (4.33.1, printed `Q20_CURRENT_SOURCE_SHA256=48241f8a…`, `Q20_COMPAT_SOURCE_SHA256=cbd19e19…`) each print `AegisOmega.fixed_riemannHypothesis`, `AegisOmega.Radix.radix_riemannHypothesis` and `AegisOmega.Band.mark_riemannHypothesis` depending only on `[propext, Classical.choice, Quot.sound]`.
  * Pins after `f29f5451` (supersede the line above): Q20 source sha256 `48241f8a7aa59ccc8fd33e2e744ac8f4f66e048caa56f1f0fd819af65e192ce6`, compat `cbd19e198442670284f3865f79d187e99def39ccc22c709bdd89916558834514`, Q20 tree `71c64d78fea42a06d0caf31aefd04064b901a918`; `q20-source.patch` `f18afc3c…` and 873 `.lean` files unchanged.

* Q11 (2026-12-27, PR #104, head `64b8f238`): how far the three kernel-checked terms are from an AEGIS proof independent of Alpöge et al. Graph count over the kernel exports in Drive `AEGIS-Q20-Mark-graph-2712.zip` (state = Mark 8; the later lint fix adds no declaration). Origin = module: `FormalConjecturesUtil.AegisQ20.Aegis*` = AEGIS, `…AegisQ20.New.*` / `…AegisQ20.Lib.*` = the Anthropic edition of Alpöge's proof, rest = Lean/Mathlib. Module origin over-counts AEGIS (several Aegis* files carry sections derived from lsernau/grh-lean). Local scripts, not committed. Not promoted.
  * Cones: Fixed 500 AEGIS / 49,744 Alpöge / 169,561 library declarations; Radix 506 / 49,744 / 169,561; Mark 721 / 49,723 / 169,565. Alpöge part = 19,009 `New.*` (the argument itself) + 30,725 `Lib.*` (adelic, Weil, GLn, class field, Shimura, CM, analytic support).
  * Split at `SampleInput` (AegisMeshV1: for primes d ≡ 9239 mod 18480 and 1/2 < β < 1, `Corners (volume d 18480) β`, a one-sided bound at one point of every window [r⁴, (r+1)⁴]). The statement needs 10 Alpöge declarations (definitions). `rh_of_samples : SampleInput → RiemannHypothesis` (Landau end) needs 191 (158 `Lib`, 33 `New`), 18 of them used directly: `entireL`, `quadTwist`, `logDerivMean`, `lambdaKResidueClass`, `exists_entireL_quadTwist_ne_zero`, `sum_vonMangoldt_div_le` and their lemmas. `fixed_samples : SampleInput` needs 49,604, i.e. all of the machine.
  * Frontier (Alpöge declarations used directly by AEGIS declarations): Fixed/Radix 787, Mark 1,029. Largest by own Alpöge cone: `New.Selmer.exists_mFoldTwist_hasDenominatorsLe` (Congruences.FitTwistsExist, 32,593), `isComparisonOperator_comparisonOp` (OneLift.LiftVolumeHeight, 25,037), `targetDim_mul_sum_hilbertSchmidtNorm_sq_le` (Spanning.SecondMoment, 19,005), `exists_lowerChain_poincare_eq` (Reduction.ShortAndEnough, 17,778), `exists_span_isAuxiliaryForm_eq_top` (Determinant.Twist.LongForms, 17,227), `normSqAt_goodProjTranslate_le` (UpperBound.Size.ArchimedeanSize, 10,285), Derivatives (4,657). Mark uses the same seven chapters and more of OneLift (154 frontier entries against 39).
  * Consequence: the three routes are independent of each other only in the AEGIS bookkeeping (fees, places, scales, the degree-8 strip). An AEGIS-independent proof means an AEGIS proof of `SampleInput` that avoids those seven chapters; the Landau end is already small and could be moved to Mathlib definitions. No existing AEGIS module produces `SampleInput` otherwise. The AEGIS-native candidate remains the Weil/CvS lane (Q0, Q2: `rh_iff_remaining_windows_actual_sharp_signed_budget`, open: the remaining-window signed Gram certificate).

## 6. Standing constraints

Reply in BHS, briefly. No sorry, axioms, fake modules or duplicates; change existing proofs only
minimally. Never touch `gate.py`, `dna.py`, `router.py`, `.env` files, secrets, `main`, #698 or the
official `FormalConjectures/Millennium/RiemannHypothesis.lean`. No merge, no force-push, no model ids
in commits; use the session's own commit trailers. Check the branch head before every push, push
through MCP, verify blobs, use `[skip ci]` for data. Do not retry Pages enabling or branch deletion
through GITHUB_TOKEN. Never declare RH proved.

## 7. Claude settings (inspected 2026-11-02; changes are the user's to apply)

AEGIS-OMEGA `.claude/settings.json` on `main`:

* `"model": "claude-opus-4-8"` is pinned for the project. Proposal: drop the pin; use Opus for
  mathematics and Sonnet for CI and housekeeping (`/model`).
* `scripts/claude-authority-guard.py` denies every shell `git push`, so each push re-emits whole
  files through MCP (a 38 KB push costs 38 KB of output). Proposal: allow `git push origin <branch>`
  when the branch is explicit and not `main`/`master`, with no `-f`, `--force*`, `--mirror`, `--all`,
  `--delete`, `:` or `+` refspecs; keep everything else denied.
* `.claude/settings.json` and `.claude/hooks/**` are deny-listed for Claude: keep that; the user
  edits them.
* Ultracode (a session option) turns every substantive task into a multi-agent workflow: keep it off
  and keep the workflow size small.
* The hooks add one short context line per prompt: fine.

New conditions (limits, plans, models, policies) are recorded here first.

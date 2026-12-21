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

* Q7 (2026-12-20 RHC release replay, PR #104 head `ad3ae5360307901a509b65f52e8d1b3757fef2fe`): release `rhc-49568580989` (tag -> `7d723d1a33165ed8e59cb805fa577d0da1d7b1f1`, prerelease) holds asset `AEGIS-rhc-49568580989-14-originals.zip`, 52774607 B, GitHub digest sha256 `de7ef69ca4c2859b4a81c9b6fdbf482d93987bec7760751dd933fa81dbfc0586` = `scripts/ci/rhc-49568580989.json` backup pin. Reruns (attempt 2), both checked out `ad3ae53` and the Li provider `35df682f3b709ffe5fbcfdd452dfa964bd622b87`, both log `RHC_SOURCE=release`:
  * run `50506302894` job `156039599130` (source-bound-final-replay) SUCCESS: `RHC_RESTORED 314`, `HISTORICAL_NATIVE_314_OLEANS_SOURCE_BOUND 49a3ff66cfcdb85b127051d455e2de8a4c17a654edbf8eddf488d4b8d4f06862`; `--trust=0` recompiled RHKreinL105AllV1 `49ae9b83…`, RHWindowL105FinalV1 `1b6c42b9…`, RHConsolidatedV1 `bd3a9354…`; axiom audit of `RHConsolidatedV1.{rh_iff_all_windows, windows_below_21_40, rh_iff_windows_from_21_40, consolidated}` passed (exit 0; audit output not echoed in the log); `RHC_NATIVE_OLEANS_317_OF_317 ad3ae53… 70a0ab0705e3e9d42fe9dc0edb0df8ad6e2c3a128b3908727c7ef9971e2d983a`; artifact `rhc-final-native-3-50506302894`.
  * run `50506302983` job `156039596067` (exact-source-kernel-join) SUCCESS: `RHC_RESTORED 317`, `SOURCE_BOUND_317_OLEANS_VERIFIED 70a0ab07…983a`; `GLOBAL_WEIL_CONSOLIDATED_JOIN_KERNEL_PASS_3_OF_3`; printed axioms [propext, Classical.choice, Quot.sound] for `RHGlobalPrimeArchFrontierV1.{global_prime_arch_iff_universal, riemannHypothesis_of_global_prime_arch}` and `RHGlobalPrimeArchConsolidatedJoinV1.{prime_arch_domination_on_certified_windows, global_prime_arch_iff_remaining_windows, global_prime_arch_iff_riemannHypothesis}`.
  * Classification: lean_kernel for these named statements only. They are window reductions and equivalences (`rh_iff_*`, `*_iff_riemannHypothesis`, `riemannHypothesis_of_global_prime_arch` needs the global prime-Arch hypothesis). RH is NOT proved; the open input remains `GlobalPrimeArchDomination` for the windows from 21/40. The 314 historical oleans are restored from the pinned archive (binary/source/context stamps checked), not rebuilt from source in this run.

* Q8 (2026-12-20 AEGIS-1912 closure replay, Drive folder from the user): `AEGIS-1912-proof.tar.zst` (10 parts; whole sha256 `112530c1e2480acbd15a65739e083fd68dc925d5e2d2391fd0e364e864aee2f3`; `logs/SLICE.sha256` = `c9a84a29…f2b0`, 36 entries OK). Index `AegisRHClosure` + 32 zero-import pieces, 218431 owned declarations, source `research/ideas/mbr/AEGIS1912` (branch `aegis/mbr-vrdp-pr102`).
  * Kernel: `LEAN_PATH=. leanchecker -v --fresh AegisRHClosure` with the session's own pinned Lean 4.33.1 toolchain (lean `e8baaa71…`, leanchecker `84bc3e7c…` = PINS.json) RC=0 in 1708 s, empty stderr.
  * Independent identity/axiom audit (own `Bind.lean`, not the package's): cone of `RiemannHypothesis` in Mathlib `0df444a3` = 4961 constants, all present and identical (kind, level params, type, value) in the pieces environment; `AegisOmega.riemannHypothesis` is a theorem whose type is exactly `RiemannHypothesis`; axioms in the whole pieces environment = [propext, Classical.choice, Quot.sound] (no sorryAx/ofReduceBool); root uses [Quot.sound, Classical.choice].
  * Dependency scope: owners table has no `New.grh` / `New.zeta_zeros_on_line` (upstream `lsernau/grh-lean@72fead10` final theorems not reachable); AEGIS final step `AegisRiemannV1` + Aegis{Discrete,Obstruction,Mesh,Price,Frame,Places,Comparison}V1 consumes Alpöge's `New.Data` machinery (geometric/analytic inputs). Not independent of that upstream; attribution in archive licences.
  * Classification: lean_kernel for `AegisOmega.riemannHypothesis : RiemannHypothesis` from this replayed binary slice. Remaining review items: human mathematical review of the Alpöge inputs and the AEGIS fourth-power arithmetic step (`AEGIS-aritmetika.pdf`), and a from-source rebuild (796 inputs + 337 ported sources) to bind the slice to source bytes.

* Q9 (2026-12-20 Astra route C × V10 explicit-formula join, local `lean --trust=0`): AEGIS-OMEGA branch `claude/prime-only-rh-derivation-b8tazu` @ `4b4a401f4cdbbe3653776bdf0e4e4a309a914b41`, `research/rh/astra/route_c/`.
  * `ZeroShellSubquadraticSummabilityV1` (sha256 `b25d0acc…026f`): with ε=1/2, the Li provider `35df682f` gives an `(n+1)^{3/2}` shell count; together with cubic Mellin decay this gives `Summable (ZeroHeightShellMassV1 g.1)` for every `WeilCompactSmoothGV1`.
  * `AstraRouteCExplicitFormulaJoinV1` (sha256 `200726e5…6b7e`) imports route C and `WeilAutocorrelationExplicitFormulaV10`. Its theorems are `HasSum` / height-limit forms of `weil_compact_smooth_explicit_formula_v1` and of `autocorrelation_explicit_formula_v10` (moment-zero autocorrelation). All 4 print axioms [propext, Classical.choice, Quot.sound]. The V10 oleans come from the fin78 closure (c85a58ca-equivalent sources); the fork job (run `37099975406`, job `111137438792`, head `4153c57a`) shows both V10 modules compiling from source, but its first failure is `WeilMomentZeroDetectionV10`.
  * Overlap: `ZeroCountingMellinSummabilityV1.weil_compact_smooth_zero_summable_v1`, already in the tree and used by V10, proves the same summability via inverse-square summability. Route C is a second, independent proof.
  * Classification: lean_kernel (local, not a hosted exact-head job) for these statements only. RH is NOT proved; the open input is positivity, `FinalSignResidualV1` ⇔ `∀ g, WeilMomentConditionsV1 g → 0 ≤ Re ∑' ρ, …`.

* Q10 (2026-12-20): `RHImpliesFinalSignResidualV1` (same branch/directory as Q9) proves `RiemannHypothesis → FinalSignResidualV1`. Under RH, `1 - conj ρ = ρ`, and the V11 Mellin factorization makes each summand `mult·normSq ≥ 0`. Checked with local `--trust=0`, standard axioms. This is the easy Weil direction only. Unconditional positivity and the converse `FinalSignResidualV1 → RH` stay open.

* Q11 (2026-12-20, Weil criterion converse): AEGIS-OMEGA `claude/prime-only-rh-derivation-b8tazu` @ `8f703c78ec991123507d2cd25a5ac814bbbb0da0`, directory `research/rh/astra/weil_converse/`.
  * `riemannHypothesis_of_final_sign_residual_v1 : FinalSignResidualV1 → RiemannHypothesis`, combined with Q10 into `final_sign_residual_iff_riemannHypothesis_v1 : FinalSignResidualV1 ↔ RiemannHypothesis`, where `RiemannHypothesis` is Mathlib's. `#print axioms` gives [propext, Classical.choice, Quot.sound].
  * Proof: functional equation, then the rightmost zero at its height; strip-seed test with a₀ ≠ 0; under FinalSign the kernel Laplace transform is holomorphic on Re>0 and equals the resolvent on Re>1/2; uniform separation of the other zeros from the segment [λ₀, λ₀+2]; identity theorem on a convex strip; x·L(λ₀+x)→0 against a₀ ≠ 0.
  * Inputs: 8 #606 modules (`589adf04`). 2 are unchanged; 6 are ported to Lean 4.33.1 with proof-only diffs in `patches/`, plus a Countable instance and one statement typo fixed (a missing integrand variable). Remaining dependencies are fin78 (c85a58ca-equivalent) and the Li provider `35df682f`. A clean rebuild of all 13 modules gives 13/13 and no sorryAx (`SHA256SUMS`).
  * Classification: lean_kernel (local `--trust=0`, not a hosted exact-head job) for the equivalence only. RH is NOT proved; the open item is still unconditional `FinalSignResidualV1`.

* Q12 (2026-12-20, hosted exact-head replay of Q11): AEGIS-OMEGA workflow `.github/workflows/rh-weil-converse-exact-head.yml`, run `50626215230` (job `156214619790`) at head `795f6de67a79573fe245ef3187ee376029f40e02`, conclusion success.
  * Builds Lean 4.33.1, Mathlib `0df444a3` and the Li provider `35df682f` (rebound as in the fork replay). It then compiles the full 83-module import closure from source with `lean --trust=0`: `route_c/` 3, `weil_converse/` 10, and `weil_converse/deps/` 70. The deps are verbatim from release `l138-close-run-49978710522-final` `close.tar.gz` (sha256 `8d31d3db…da5e`), hashed in `DEPS.sha256`. Result `DONE 83 FAIL 0`; the job also fails on any `declaration uses 'sorry'`.
  * Axiom audit: `final_sign_residual_iff_riemannHypothesis_v1` and `riemannHypothesis_of_final_sign_residual_v1` both give [propext, Classical.choice, Quot.sound]; `#print RiemannHypothesis` is Mathlib's definition. The first run `50625660147` failed only in the workflow's own hash-check step, before any Lean step.
  * Classification: lean_kernel (hosted exact-head) for `FinalSignResidualV1 ↔ RiemannHypothesis`. This replays the equivalence only; unconditional `FinalSignResidualV1` stays open on this route.

* Q13 (2026-12-20, AEGIS2012 quadratic route, local replay in this session): formal-conjectures `aegis/mbr-vrdp-pr102` @ `1faee9c53210e03c8f256997b5c859c35965bcb4`, `research/ideas/mbr/AegisQuadraticRiemannV1.lean`, declaration `AegisOmega.quadratic_riemannHypothesis : _root_.RiemannHypothesis` (`rh_of_samples quadratic_samples`).
  * Inputs: 25 sources (5 core + 20 new, per `AEGIS2012/OBJECTS.tsv`), all source sha256 match; 796 external `Lib/`/`New/` objects from Drive `obj.796.tar.zst` (parts match `cache796.parts`, whole `09f325f6…cd4d`, `cache_check.py` → `CACHE_OK 796`). The external objects contain no Mathlib paths. Toolchain lean `e8baaa71…`, leanchecker `84bc3e7c…`, and all 8 package revisions match `PINS.json`.
  * Build: all 25 compiled from source with `lean --trust=0` and the recorded flags (`-DmaxSynthPendingDepth=3 … -DwarningAsError=true`): 25/25. Default flags fail `AegisColengthV1` with an elaboration error (instance search), not a kernel error. All 25 own objects are byte-identical to the shipped ones.
  * Own identity/axiom audit (`BindQ`, theorem values traversed): the Mathlib cone of `RiemannHypothesis` is 52533 constants, 0 differences in kind/levels/type/value; the root is a `thm` whose type is exactly `RiemannHypothesis`; the root cone is 218417 declarations (= their `KERNEL.log`); root axioms are [Quot.sound, Classical.choice, propext]; `#print axioms` agrees.
  * Kernel: `leanchecker -v --fresh AegisQuadraticRiemannV1` over the whole environment (Mathlib + 796 external + 25) RC=0 in 3174 s, empty stderr. This is the full `--fresh` pass that their package (`AEGIS-kvadrat.html`, `POCNI-OVDJE.md`) lists as not yet done.
  * Correction to Q8: the Q8 `Bind.lean` used `value?` without `allowOpaque`, so its `ROOT_AXIOMS`/`ROOT_CONE 4962` only covered the statement. Q8's conclusion still holds because the whole Q8 environment contained only the 3 standard axioms and the fresh leanchecker passed.
  * Not covered: the 796 objects are not rebuilt from source here (provenance only, since the kernel re-checked them); there is no independent mathematical review of the Alpöge inputs (`lsernau/grh-lean@72fead10`) or the AEGIS steps; and the in-progress `seven_sixths` variant (Drive `AEGIS-2012-Delta14.tar.xz`, 3 changed external objects FirstFactors/GluingMaps/LiftVolumeHeight, no sources yet) is not checked.
  * Classification: lean_kernel for this declaration from this local replay. Evidence kinds are not promoted; review items as above.
* Q14 (2026-12-20, AEGIS2012 `seven_sixths` route, local replay in this session): formal-conjectures `aegis/mbr-vrdp-pr102` @ `20ecb85c400f0467e19be1fdb261925180771b9f`, `research/ideas/mbr/AEGIS2012/dense/`, declaration `AegisOmega.seven_sixths_riemannHypothesis : _root_.RiemannHypothesis` (signed cost `275 f a (log b)^{7/6}`).
  * Inputs: sources assembled by the pinned `dense/replay.py` (default mode; `PORT.patch`/`LOCAL.patch` applied), "SOURCES_OK 796 + 29 + 3"; `dense/SHA256SUMS` OK. 782 unchanged external objects reused from the Q13 `obj.796` set; the 14 external modules listed in `dense/OBJECTS.tsv` were rebuilt from source.
  * Build: 46/46 (14 external + 32 AEGIS) compiled with `lean --trust=0` and the recorded flags; all 46 objects byte-identical to the `object` column of `dense/OBJECTS.tsv` (3 externals actually changed: FirstFactors `5d65c62f`, GluingMaps `ebcaf869`, LiftVolumeHeight `2a123d0c`; root `AegisSixthRiemannV1` `bc1f7fe4`).
  * Audit (`BindQ` adapted): Mathlib cone 52533, 0 differences; root `thm` of type exactly `RiemannHypothesis`; root cone 218424 (= package); axioms [Quot.sound, Classical.choice, propext].
  * Kernel: `leanchecker -v --fresh AegisSixthRiemannV1` RC=0 in 3369 s, empty stderr.
  * Classification: lean_kernel for this declaration from this local replay. Not promoted.
* Q15 (2026-12-20, AEGIS2012 `split` route, local replay in this session): formal-conjectures `aegis/mbr-vrdp-pr102` @ `8db0e4268ab2edd998ae19913cd6e8ed160664e6`, `research/ideas/mbr/AEGIS2012/split/proof/AegisSplitRiemannV1.lean`, declaration `AegisOmega.split_riemannHypothesis : _root_.RiemannHypothesis` (`rh_of_samples split_samples`; one-sided bound `x R_{d,q}(x) <= sqrt x exp(21 sqrt(log x log log x))` for large x).
  * Inputs: 18 sources (7 carried, 11 new, per `split/OBJECTS.tsv`) taken from the commit, all source sha256 match; the 36 overlapping `.lean` files in Drive `AEGIS-Split-izvor.zip` (sha `37e8f2c6…`, `CONTENTS.sha256` OK) are byte-identical. Base = the Q14 environment.
  * Build: 18/18 with `lean --trust=0` and recorded flags (cwd = source dir, relative paths; absolute paths change the embedded module name and give different but valid objects); all 18 objects byte-identical to `split/OBJECTS.tsv`.
  * Audit: Mathlib cone 52533, 0 differences; root `thm` of type exactly `RiemannHypothesis`; root cone 218465 (= package); axioms [Quot.sound, Classical.choice, propext].
  * Kernel: `leanchecker -v --fresh AegisSplitRiemannV1` RC=0 in 3256 s, empty stderr. This is the separate full `--fresh` that the package (`POCNI-OVDJE.md`) lists as NOT_RUN.
  * Not covered (Q14, Q15): the 782 reused external objects are not rebuilt from source (the fresh kernel pass re-checks them); no independent mathematical review; the method relies substantially on Alpöge (`lsernau/grh-lean@72fead10`), so independent authorship is not claimed.
  * Classification: lean_kernel for this declaration from this local replay. Evidence kinds are not promoted.

* Q16 (2026-12-20, follow-up to Q14/Q15, local, this session): closing the gaps listed in Q15.
  * External rebuild: all 796 external (non-Mathlib) modules of obj796 recompiled from source with `lean --trust=0` and the recorded flags, one at a time against obj796; 796/796 objects byte-identical. This closes "reused external objects not rebuilt from source".
  * Shadowing scan over the `split` environment: 64541 non-base declarations; 0 axioms; 0 unsafe opaque; 27 non-safe, all `partial` `_unsafe_rec` helpers; 0 instances on ℂ or ℝ; 86 names in Mathlib namespaces (70 generated eq/simp/congr, 16 new lemmas/defs with new names); no Mathlib declaration redefined. The root statement uses Mathlib's `RiemannHypothesis` (`RiemannZeta.lean:185`).
  * Second kernel (Lean4Lean, pinned source 8a3735aa, 27/27 modules match its MODULES.tsv): per-module `replayFromImports` over the 840 non-base modules of the `split` cone: 839/840 accepted (63880 declarations added, 0 rejected; `AegisSplitRiemannV1` added=3). The remaining module, `Lib.PadicComparison.Primitive.PeriodCoefficients`, is killed by the 15 GB memory limit while checking `New.Variety.tiltTheory` (RSS > 13 GB; run alone twice). This is a resource limit, not a rejection; the module is covered only by the C++ kernel (Q13–Q15). The full-cone Lean4Lean run is also infeasible under 15 GB.
  * Narrowed (2026-12-21): a copy of Lean4Lean's `Replay` (`Lean4Lean/Skip.lean`, one added option: named declarations go to the native kernel, everything else unchanged) run on `PeriodCoefficients`: RC=0, 72 declarations added, 71 by Lean4Lean, only `New.Variety.tiltTheory` by the native kernel. So every non-base declaration of the `split` cone except this one def is accepted by Lean4Lean (63880 + 71). The def's value is small (DAG 1630 nodes, unshared tree 54717; type 172/763), so the blow-up is in Lean4Lean's reduction/defeq, not term size.
  * Closed (2026-12-21): bisection with a piecewise Lean4Lean probe: all 22 sub-terms of `tiltTheory` (binder types, `let` values, constructor args), the body, and the value with the first 5 binders opened all pass in 4–32 s; the blow-up appears only when Lean4Lean first checks the binder type `[Algebra Ω ℂ_[p]]` and then the rest in the same state. Clearing one cache at a time: only a retained `whnfCoreCache` reproduces it (9 GB in ~140 s); with any other cache retained it passes in 4–8 s. A Lean4Lean build identical to pin 8a3735aa except that `whnfCoreCache` is never written (one line in `TypeChecker.lean`; a memo table, no effect on what is accepted) checks the whole module `Lib.PadicComparison.Primitive.PeriodCoefficients`, `tiltTheory` included: RC=0, added=72, peak RSS 5.6 GB. So all 840 non-base modules of the `split` cone are accepted by Lean4Lean: 839 by the unmodified pin, 1 by the no-whnfCoreCache build. The memory pathology is a Lean4Lean performance issue (cache entries steer later reduction), not a property of the proof.
  * Open: no independent mathematical review of the route (relies on Alpöge's method).
  * (superseded) Open: Lean4Lean on `tiltTheory` with more memory; no independent mathematical review of the route (relies on Alpöge's method).
  * Classification unchanged: lean_kernel for the declaration (C++ kernel). Evidence kinds are not promoted; RH is not declared proved.

* Q17 (2026-12-21, reading review, not a proof check): the last step of the route, `AegisMeshV1.rh_of_samples` / `zero_exclusion` and `AegisObstructionV1.no_zero_of_cap`.
  * `RiemannHypothesis` follows from `zero_exclusion` (no zero with `re s > 1/2`) plus the functional equation via `Gammaℝ` for `re s < 1/2`. `zero_exclusion` picks, per test point, a prime `d ≡ 9239 (mod 18480)` (so `d ≡ 7 mod 8`, coprime to 18480) whose quadratic twists have no zeros on the needed segment (`exists_entireL_quadTwist_ne_zero`, the unconditional twist-selection density estimate, attributed to Alpöge et al.).
  * The weight is `λ(n) = Λ(n)(1 − χ_K(n))` on `n ≡ 1 (mod q)`, which is nonnegative. `Cap (volume d q) β` is a one-sided bound `volume n ≤ C·n^β` on a smoothed remainder of its partial sums; `no_zero_of_cap` is a Landau-type argument (one-sided bound + nonnegative coefficients ⇒ abscissa ≤ β+1 for the surplus, then no zero of `ζ` in `re s > β`). Classical in shape.
  * `SampleInput` asks for that bound only at one point `t ∈ [r⁴,(r+1)⁴]` per interval (`Corners`); `upper_of_corners` (mesh plus curvature/`tangent`) interpolates to all `n` with exponent loss 1/2, which is why `β ≥ 1/2` suffices. The closing layers add no new strength and look sound as stated.
  * Correction (attribution, checked on the `split` environment): `SampleInput` is supplied by the AEGIS chain, not by an upstream theorem. `split_riemannHypothesis := rh_of_samples split_samples`; `split_samples` applies `split_power` (`AegisSplitBoundV1`: `x·R(x) ≤ x^β` eventually, for every `β > 1/2`) at `t+1`, `t = r⁴`, and uses `node_interval`. `split_power ← split_21 ← split_envelope ← split_real` (`exp(C√(log x·loglog x))·√x`, C > 13/3·√22) and the AEGIS modules below it. No upstream (`New.*`/`Lib.*`) declaration in the cone has this strength: the strongest upstream bound on `primeRemainder` is `eventually_abs_primeRemainder_le` (`|R(y)| ≤ (log y)^(−B)`, Siegel–Walfisz/Tauberian strength), and no upstream module mentions `RiemannHypothesis`. AEGIS also does not call upstream Theorem A/B (`span_short_integralRamified_eq_top`, `enough_forms`) directly; it proves its own square variants (`span_isSquareShort_ramifiedSourceForms_eq_top`, `square_cover`, `indexLe_many_square`). The upstream inputs used directly (721 names, from 44 AEGIS modules) are lower-level: data existence (`New.Reduction.Data.*`), the prime-sum identities (`PrimeSums.totalRemainder_eq`, `mainAmount`, `le_mainAmount`, `card_aPlaces`), Theorem-A components (`exists_lowerChain_poincare_eq`, `integralRamified`, `projectedPoincare`), the second-moment spanning results (`isSpread_goodPoincare`, `goodPoincare`), archimedean size, divisibility/short columns, `PrimeError` definitions and PNT-level lemmas, and the twist selection. So: the power-saving bound is an AEGIS derivation on top of Alpöge et al.'s machinery; the route is not independent of it, and independent authorship of the machinery is not claimed.
  * Correction (second kernel, precise): fresh C++ `leanchecker` passed the whole `split` cone (Q15). Lean4Lean checked only the 840 non-base modules (Mathlib, Init, Std, Batteries etc. were not re-checked by it): 839 by the unmodified pin 8a3735aa; the 840th (`PeriodCoefficients`) was killed by memory under the pin and was accepted only by a build differing in one line (`whnfCoreCache` not written; Q16). That is not a rejection, but it is also not a complete second check by the unmodified pin.
  * Kernel status unchanged (Q13–Q16). Not promoted; RH is not declared proved.

* ERH-LANES-01 (2026-12-21, evidence recovered; no new replay): the [migration stub](https://github.com/Aegis-Omega/formal-conjectures/blob/1b7f0d4050cca8f88628ad6841ebd3199b14c576/research/ideas/erh_s3/README.md) points to `Aegis-Omega/Aegis-Omega-aegis-research-lanes`, branch `claude/prime-only-rh-derivation-b8tazu`, commit `f6513ca2d10dd5d9eca3c33e8d813bb611799229`. Do not infer that the source is missing from a placeholder or missing import on formal-conjectures #104, or recreate this work.
  * **Existing general interface:** [`AegisUncond.lean`, lines 12–41](https://github.com/Aegis-Omega/Aegis-Omega-aegis-research-lanes/blob/f6513ca2d10dd5d9eca3c33e8d813bb611799229/erh-cyclotomic/unconditional/AegisUncond.lean#L12-L41) defines `ExtendedRiemannHypothesis K` for an arbitrary number field. `AegisERH.erh_of_factorization` proves it **under `hfac`**, the stated factorization of the Dedekind zeta series into Dirichlet L-functions for Re s > 1; its proof identifies the continuation and applies imported Dirichlet GRH. Do not remove or generalize the factorization premise without proof.
  * **Existing unconditional cyclotomic result:** [`erh_cyclotomic` and `isDedekindZeta_prod_primitive`](https://github.com/Aegis-Omega/Aegis-Omega-aegis-research-lanes/blob/f6513ca2d10dd5d9eca3c33e8d813bb611799229/erh-cyclotomic/unconditional/AegisUncond.lean#L43-L60) give ERH for every cyclotomic extension of ℚ and a non-vacuity witness for the analytic continuation. TauCeti supplies the factorization; Alpöge's Lean development supplies GRH. The [archived build log](https://github.com/Aegis-Omega/Aegis-Omega-aegis-research-lanes/blob/f6513ca2d10dd5d9eca3c33e8d813bb611799229/erh-cyclotomic/unconditional/build-log.txt) records 29,742 jobs, build EXIT 0, three standard axioms on the named declarations, and `leanchecker AegisUncond` exit 0. It is not a fresh replay of all imports and was not rerun for this handoff.
  * **S₃ route:** [`dedekindERH_K_iff`](https://github.com/Aegis-Omega/Aegis-Omega-aegis-research-lanes/blob/f6513ca2d10dd5d9eca3c33e8d813bb611799229/erh-cyclotomic/AegisERH/S3Bridge.lean#L150-L175) relates ERH for ℚ(ζ₃, ∛2) and the cubic fixed field, under the stated nonvanishing of ζ and L(χ₋₃) off the line in the strip. [`S3Euler.lean`](https://github.com/Aegis-Omega/Aegis-Omega-aegis-research-lanes/blob/f6513ca2d10dd5d9eca3c33e8d813bb611799229/erh-cyclotomic/AegisERH/S3Euler.lean#L141) separately gives the cubic Hecke Euler-factor bridge. The critical-line statement for ψ is not supplied by these modules. No independent AEGIS all-number-field ERH claim follows. Keep the vendored OpenAI route on #106 separate.
  * **Resume here:** check new candidate declarations against these pinned interfaces and their actual hypotheses before opening a new proof task. For major discoveries, append to this handoff with exact ref, declaration, assumptions, evidence/log and what remains open; never substitute a summary or a green CI badge for the source.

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

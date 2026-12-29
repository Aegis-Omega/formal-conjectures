# CvS 13/8 (half-width 13/16): Lean interface for the Gram side

Pin `Aegis-Omega/formal-conjectures@0663bb96d81a59348246972ee519c86f25f34047` · Lean 4.33.1 (`819816b2e0a3`) ·
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
**Checked on `CvSSharpMomentWindowV1`; canonical import of `CvSActualMomentWindowJoin2V1` UNKNOWN**
(its ~300-module actual-input closure is not in the checkout). Conditional; not a closed window; not RH.

## Declarations (import `CvSWindowL138InterfaceV1`)

| name | statement (full elaborated types: `logs/CvSWindowL138InterfaceV1.log`) |
|---|---|
| `AEGIS.CvSWindowL138InterfaceV1.window_13_16_of_gram` | `∀ {ε}, 0 < ε → ∀ lam Brow, hfin(ε, lam, Brow) → hlow(Brow) → ∀ g hm r a hw, 2r ≤ 13/8 → 0 ≤ Re Σ' ρ …` |
| `AEGIS.CvSWindowL138InterfaceV1.window_13_16_of_hB` | `∀ lam, (∀ c, rowBudget lam c ≤ 63 * lowForm c) → ∀ g hm r a hw, 2r ≤ 13/8 → 0 ≤ …` |
| `AEGIS.CvSWindowL138GramV1.rowBudget lam c` | exact `hfin` left side: NP = 1500, `Tτ = 19`, `ε = 7/5` |
| `AEGIS.CvSWindowL138GramV1.lowForm c` | `(Σ_{a,b ∈ lowFreq} lowCoeff c a · conj (lowCoeff c b) · cvsEntry 5 (13/8) a b).re` |
| `AEGIS.CvSWindowL138GramV1.hlow_of_hB` | `hB → hlow` for `Brow = rowBudget lam` (uses `kappa_ge_63` at `T = 21/50`) |
| `AEGIS.CvSWindowL138InterfaceV1.dC_eq_dR` | `dC l = ((dR l : ℚ) : ℂ)` by `rfl`: the window's `d` is the shared `dR` |
| `AEGIS.CvSWindowL138InterfaceV1.center_eq` | `center i = i.val − 359` (`rfl`) |

Fixed data in both: `M = 5`, `L = 327/200`, `LT = 13/8`, `m = 11/10`, `K = 360`, 719 atoms
`augment (fun i : Fin 719 => momentAtom (13/8) (center i))` (721 functions = 719 atoms + 2 moment functions,
`augment_family_L138`, `augment_cont_L138`), 719 Gram coefficients `c : Fin 719 → ℂ`, `d = dC`, `j = jB`,
`s = sTab LH`, `T = 21/50` (`trace_premises_L138`), `R = 360` (`center_bound`), `NP = 1500`,
`Tτ = 19` (`CvSTauFarL138ShortV1.tau_abs_le_after_1500`), `hLTM` (`lt_log_six`).

## Open binders and owner

| binder | type | owner |
|---|---|---|
| `ε`, `0 < ε` | `ℝ` | Codex (`7/5` in `window_13_16_of_hB`) |
| `lam` | `(Fin 719 → ℂ) → Fin 719 → ℂ` | Codex (actual projector) |
| `Brow`, `hfin` | as in `window_13_16_of_gram` | Codex; `Brow := rowBudget lam` gives `hfin` by `le_rfl` |
| `hlow` | as in `window_13_16_of_gram` | follows from `hB` (`hlow_of_hB`); Codex alternatively |
| `hB` | `∀ c, rowBudget lam c ≤ 63 * lowForm c` | Codex (matrix certificate) |

Codex's `Hfin1500Binding.rowBudget` / `brow63 5 center` are textually the same quantities with `Icc (-1500 : ℤ) 1500`
instead of `Finset.Icc (-((1500:ℕ):ℤ)) (1500:ℕ)`; the identification is a one-line lemma once both are in one closure.

## Inputs supplied by Claude

* τ: `manifests/tau_kernel_boxes_L138_k1_1500.json` (1500 kernel boxes, `CvSTau2L138AllV1.tau_mem_all`, scale `2^48`).
  `CvSTauV2InclL138V1.tau_mem_v2` covers the old v2 boxes for 1498 k; NOT k = 1295, 1304 (kernel hi is 1 ulp above v2).
  Bind the full inclusion to the final box table and its matrix hash.
* diagonal (DONE, kernel): `CvSDiagL138V1.diag_mem_v2 : 5 ≤ M → n.natAbs ≤ 360 →
  dLo |n| ≤ cvsEntry M (13/8) n n ≤ dHi |n|`, where `dLo/dHi` are exactly the 361 v2 diagonal boxes of
  `original-dyadic-boxes.json` (`CvSDiagL138DataV1`); 119 chunk modules rc=0, `leanchecker` exit 0;
  `CvSDiagL138ControlV1.control_n1` is the control goal `cvsEntry 5 (13/8) 1 1 ∈ [62751943323787, 62751943323805]/2^48`.
  No v2 diagonal box needs widening (kernel enclosures leave ≥ 3 ulp slack).

## Replay

`bash replay.sh FC OUT CvSWindowL138InterfaceV1` (FC = pin checkout, `LEAN_PATH` with Mathlib `0df444a`);
the same for `CvSTauV2InclL138V1`, `CvSDiagL138V1`. Every source is SHA-checked against `manifests/closure_*.json`.

## Binding to the final table `boxes_l138.json` (sha256 `f052da94bcc77ee4d9f50d4647e1a166806a8ff5d1a04657e8a7d8877ff35e43`)

* τ: `CvSTauFinalL138V1.tau_mem_final : 5 ≤ M → 1 ≤ k ≤ 1500 → v2Lo k/2^48 ≤ tau M (13/8) k ≤ v2Hi k/2^48`
  for ALL 1500 k (no exceptions); its data equal the final table (k = index 1..1500; index 0 is the k = 0 placeholder),
  which differs from v2 only by hi+1 at k = 1295, 1304. `--trust=0` rc=0, `leanchecker` 0.
* diagonal: `CvSDiagL138V1.diag_mem_v2` data (`CvSDiagL138DataV1`) equal the final table's 361 diagonal boxes.
* `binding/check_table_binding.py` re-checks both equalities from the table bytes (`binding/binding_receipt.txt`).

## Codex handoff for the conditional row bound

The matrix witness is for SHA-256
`fc21715829d5cf135cb49a5e6ba9f937ffabf4e307654e277e390bf023f7624b`.
The bounds use the same `boxes_l138.json` identified above.

```lean
def AEGIS.CvSL138ChecksV1.CentreIntervals : Prop :=
  ∀ i j : Fin AEGIS.CvSL138IntegerCheckV1.dim,
    let e := (AEGIS.CvSL138IntegerCheckV1.witness i).entries.getD j.val ⟨0, 0⟩
    |AEGIS.CvSL138CentredMatrixV1.lowerForm i j -
      (e.mid : ℝ) / 2 ^ AEGIS.CvSL138IntegerCheckV1.matrixBits| ≤
      (e.rad : ℝ) / 2 ^ AEGIS.CvSL138IntegerCheckV1.matrixBits

theorem AEGIS.CvSL138HBV1.hB_of_checks
    (hCentre : AEGIS.CvSL138ChecksV1.CentreIntervals)
    (hAllowance : AEGIS.CvSL138AllowanceEvalV1.checkAllowance = true) :
    ∀ c : Fin 719 → ℂ,
      AEGIS.CvSWindowL138GramV1.rowBudget AEGIS.CvSL138ProjectorV1.lam c ≤
        63 * AEGIS.CvSWindowL138GramV1.lowForm c
```

The checkpoint replay at `1d297248e18ce5d622fa1f55d77c75be464f2b57`
checks `hB_of_checks` with both analytic enclosures and applies it to
`window_13_16_of_hB` on the same projector. Both finite checks remain open.

Run `bash codex_l138/replay-hb.sh EXISTING_OLEANS OUTPUT_DIR` with the verified
projector, analytic inputs and certificate oleans on the import path.

## Perturbation allowance

`CvSL138AllowanceNearClosedV1.allowance_ok_of_models` proves the original
`CvSL138AllowanceEvalV1.checkAllowance = true` from two interval equalities.
The names below are in `CvSL138AllowancePartsV1`, `CvSL138CentreEvalV1`
and `CvSL138AllowanceNumeralsV1`.

```lean
(hNearModel : nearModelSum normNearIv nearDenomIv = values.nearModelSquares)
(hFarModel : farModelSum farBaseIv = values.farModelSquares)
```

The low-row, far-row, far-column and tail-row maxima and the final integer
comparison are proved. The tail maximum is at index 635 (mode 277).
`CvSL138AllowanceNearClosedV1.nearErrorSum_eq` proves
`nearErrorSum = values.nearErrorSquares`. It checks 361 rows per family and
derives the other 360 by exact reflection.
Module exit codes and axiom reports are in `codex_l138/evidence/hb/`.

Run `bash codex_l138/replay-allowance.sh EXISTING_OLEANS OUTPUT_DIR` with the
checkpoint numerical oleans and pinned Mathlib on the import path. Each
Lean and leanchecker process is limited to 120 seconds and 12 GiB.

## Margin in the original coordinates

`CvSL138MatrixMarginV1.centre_margin` proves
`realMargin * energy z ≤ form lowerForm z` from `CentreIntervals` for
each complex vector `z : Fin 719 → ℂ`. The certified value is
`realMargin = 931886896865896160406158794 / 2^128`.
`centre_scaled_margin` retains each coordinate's diagonal multiplier.
Both statements use the same certificate rows and matrix intervals.

## Reflecting the model caches

`CvSL138CentreReflectionV1.reflect n` sends frequency `n` to `-n` in the
721-mode band. The following fixed-point identities recover the other side
of a cache from values at 361 modes, including zero.

```lean
moment_even_reflect (p : ℕ) (hp : p = 0 ∨ p = 2) (n : Band) :
  momentIv p (reflect n) = (momentIv p n).neg
moment_one_reflect (n : Band) :
  momentIv 1 (reflect n) = momentIv 1 n
farDiag_reflect (n : Band) :
  farDiagIv (reflect n) = farDiagIv n
farBase_reflect (n m : Band) :
  farBaseIv (reflect n) (reflect m) = farBaseIv n m
nearNumer_false_reflect (n : Band) :
  nearNumerIv false (reflect n) = nearNumerIv false n
nearNumer_true_reflect (n : Band) :
  nearNumerIv true (reflect n) = (nearNumerIv true n).neg
```

The companion `entry_reflect` states `entryIv (-n) (-m) = entryIv n m`.
These are equalities of both endpoints at precision 224. The `normNearIv`
cache can use the recovered near numerators before applying its usual
column stencil. `CvSL138AllowanceNearDenomV1.denomData_eq` supplies both
checked values of `nearDenomIv`.

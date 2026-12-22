# W1316-02: windows up to 13/16 (local kernel junction)

2026-12-22, Claude. Local `lean --trust=0` (Lean 4.33.1, Mathlib `0df444a3`); no CI run, no `leanchecker`.

Proved in one Lean environment (`Junction1316V1.lean`), axioms [propext, Classical.choice, Quot.sound] for all three:

* `AEGIS.Junction1316V1.window1316 : Window1316` (equal to `AEGIS.CvSWindowL138ClosedV1.window_13_16`)
* `AEGIS.Junction1316V1.window_le_13_16 : L ≤ 13/16 → WindowArithmeticNonpositiveV1 L`
* `AEGIS.Junction1316V1.rh_iff_windows_above_13_16 : RiemannHypothesis ↔ ∀ L, 13/16 < L → WindowArithmeticNonpositiveV1 L`

This closes the step W1316-01 left open, the instantiation of `Window1316` by `window_13_16`. The windows above 13/16 stay open.

## Environment (`lean_path.txt`, in that order)

1. `RHWindowL138ExhaustionV1` and the junction, compiled here.
2. 24 support modules (`support24_order.txt`), compiled here from the sources of this branch (`AegisRH/PR606`, `PR606/Source`, `SmallWindow`; the path of each is in `support24_build.log`, sha256 in `SOURCES.sha256`). No object from another build is used for them.
3. Release `l138-close-run-49997652890-final` (`close.tar.gz` sha256 `935d6fff…ad36`): 503 objects, all equal to its `OLEANS.sha256`; receipt `close-kernel-receipt.json`.
4. Its base, from the releases named in `.github/actions/l138-close-setup` (branch of PR #100): 868 models objects (run 47645691140) and 375 centre objects (runs 49767942307, 49840303685), all equal to those runs' `OLEANS.sha256`.
5. Li provider `35df682f` (`Lc`, `Hadamard`; local `lake build`), Mathlib `0df444a3`.

Trust boundary: layers 3 and 4 are bound by sha256 to the GitHub runs that built and checked them (`--trust=0` and `leanchecker` there); they were not rebuilt here. `OLEANS.sha256` lists the 26 objects built here.

Evidence kind: lean_kernel for the three declarations above, as a local compile. Not RH: the windows above 13/16 remain open.

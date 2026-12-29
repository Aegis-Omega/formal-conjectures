# Krein trigram (PR53 imports) — lokalni kernel replay na pinu

Pin `Aegis-Omega/formal-conjectures@0663bb96d81a59348246972ee519c86f25f34047` (git checkout, `git ls-files`),
Lean 4.33.1 (`819816b2e0a3`), Mathlib `0df444a`. Provider: `.baseline` = `e279d5765b2d…` (workflow blob `c29025bd…`),
`.li-provider` = `35df682f…` (Factorization blob `10d38a54…`); `python3 research/rh/m8_kernel_v1/replay.py provider` rc=0
(lake build 3713/3713). `replay.py` blob `f9c96bee…` (= workflow pin).

Izbor modula: `resolve_trigram.py` = stage-1 resolver iz `.github/workflows/rh-trigram-exact-head-v1.yml` (adapter za
`RHKreinCorrectionSymbolV1`/`RHKreinExplicitCorrectionV1`, četiri header-only `.lean.src` s pinovanim blobovima,
samo bajt-identični duplikati, arhivski fallback). `RHKreinFifteenthCellDirectCorrectionV1` generisan iz `gen.py`
(blob `8fc5e389…`) / `model.py` (blob `834ba9df…`), sha256 `0d3845e4…`. Zatvorenje: **145 modula** (= workflow TOTAL).

Rezultat: 145/145 `lean --trust=0` rc=0 (`trigram_run.log`; modul 136 jednom ubijen bez loga zbog memorije,
ponovljen rc=0); svih 482 `#print axioms` = `[propext, Classical.choice, Quot.sound]`; bez `sorry`/`ofReduceBool`;
`leanchecker RHKreinTrigramAdaptiveV1` exit 0, `leanchecker WeilWindowExhaustionV1` exit 0.

Ključne deklaracije: `AEGIS.RHKreinTrigramAdaptiveV1.window_two_fifths_trigram_v1 :
WindowArithmeticNonpositiveV1 (2/5)`, `window_le_two_fifths_trigram_v1`, `zero_quadratic_margin_trigram_v1`,
`finiteIntervalCertificate_trigram_v1`, `pointwiseCertificate_trigram_v1`.

Napomena: monolitni `RHKreinTrigramAdaptiveV1.lean` iz uploada (blob `0075190c…`) NIJE pinova verzija (`1c5af3c2…`) i
nije kompajliran. Prozor 2/5 je ispod postojeće granice 4/5 (README_RECEIPT za `window_le_four_fifths`); ovo je
nezavisni replay postojećeg rezultata na pinu, ne novi frontier. Nije RH.

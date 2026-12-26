# Codex L138 handoff · 1. decembar 2026.

Cilj je zatvoriti prozor poluširine (13/16) primjenom
`AEGIS.CvSWindowL138InterfaceV1.window_13_16_of_hB` na
`AEGIS.CvSL138ProjectorV1.lam`. Prozor je i dalje otvoren.
Pin je `0663bb96d81a59348246972ee519c86f25f34047`, Lean je 4.33.1
(`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), a Mathlib je
`0df444a360eaa60ab8c11dca51a86af692955474`.

| Podatak | SHA-256 |
| --- | --- |
| `boxes_l138.json` | `f052da94bcc77ee4d9f50d4647e1a166806a8ff5d1a04657e8a7d8877ff35e43` |
| `matrix_analytic_boxes.json` | `fc21715829d5cf135cb49a5e6ba9f937ffabf4e307654e277e390bf023f7624b` |
| `analytic_witness.json` | `4b8b62d26e4497b8e9cacc50aafdc78824752d12706fbf3fbcd5a0c9459edf5c` |
| `reference/codex_handoff_L138.zip` | `14073928f6b2c45c810390e7e351f13d02f5416473cf2a7979cb02d8d08ea242` |
| `reference/AEGIS-hfin-NP1500-evidence.zip` | `ed5aa12d3a6502ea50eee1e94777f47887fe3167550be7dc9b00d0fdc77964eb` |

`table.diff` ima dvije promjene. Gornje granice τ za (k=1295,1304)
uvećane su za po jedan ulp na skali (2^{-48}). Svjež Lean replay
ovdje potvrđuje cjelobrojne inkluzije 1500 boksova. Analitičke inkluzije
treba priključiti preko `CvSL138AnalyticInputsV1.lean`.

## Provjereni iskazi

- `matrix_nonneg` koristi svih 719 redova i uključuje radijuse matrice na
  skali (2^{-112}). Iskaz vrijedi nad kompleksnim vektorima.
- `margin_exact` daje cjelobrojnu marginu `931886896865896160406158794`
  za skaliranu matricu (2^{128}DAD).
- `lower_bound` prenosi perturbacije, uključujući `gramTail2` i
  međučlanove, uz eksplicitnu pretpostavku `requiredAllowance ≤ allowance`.
- `lower_mem_entry` i `allowance_of_check` daju ispravnost provjera koje
  vežu realnu centriranu formu i perturbaciju za cjelobrojne podatke.

`evidence/fresh` sadrži 1.460 potpunih izvještaja `#print axioms`, s
izlazom 0 za Lean i svih šest ciljanih `leanchecker` provjera. Uspješni
ispisi imaju samo podskup standardnog skupa
`[propext, Classical.choice, Quot.sound]`. Sačuvani neuspjeli pokušaj
`evidence/prior/CvSL138CentredTransferDiag.log` ima izlaz 1 i ispis
`sorryAx`. Kasniji `CvSL138CentredTransferV1.log` i novi replay
potvrđuju stvarnu deklaraciju `lower_bound`.

## Replay provjerenih modula

Koristi Lean i `leanchecker` na `PATH` i Mathlib s zavisnostima na
`LEAN_PATH`. Opcionalni `L138_MATHLIB_DIR` provjerava Mathlib pin u
njegovoj git kopiji. Predmemorija sadrži 119 L138 olean datoteka iz
x86_64 Linux okruženja. Preuzmi je uz ZIP kao
`L138_codex_oleans_lean4.33.1.tar.zst`.

```bash
sha256sum -c SHA256SUMS
tar --zstd -xf /putanja/do/L138_codex_oleans_lean4.33.1.tar.zst
sha256sum -c OLEANS.SHA256
bash replay.sh --check
python3 scan_axioms.py evidence/fresh --count 1460 --files 7
```

Za postojeću predmemoriju na drugoj putanji postavi `L138_OLEAN_DIR`.
`bash replay.sh --compile-missing` kompajlira nedostajuće module iz
`replay-order.tsv` uz `--trust=0`. ZIP već sadrži generisane Lean
literale. Njihovi izvoznici provjeravaju hashove ulaza.

## Otvoreni L138 ciljevi

1. `lean/L138CentreIntervalsGoal.lean` ispisuje puni cilj za pripadnost
   svih `lowerForm i j` ćelija intervalima iste matrice.
2. `lean/L138AllowanceCheckGoal.lean` ispisuje `checkAllowance = true`.
   Pojedinačna provjera u kernelu dosegla je vremenski limit.
3. Za isti `lam` i `Brow = rowBudget lam`, moduli `CvSL138ProjectorV1`
   i `CvSWindowL138HfinIdentitiesV1` trebaju `CvSWindowL138GramV1.olean`.
   Analitički ulazi trebaju `CvSRowTailV1`, `CvSTauV2InclL138V1`
   i `CvSDiagL138V1` s pripadajućim zavisnostima. `TauBoxes` i
   `DiagonalBoxes` u `CvSL138BoxPremisesV1.lean` daju tačne tipove.
   `CvSL138ActualGapV1.lean` veže formu za stvarni `rowBudget lam` i
   `lowForm` nakon tih importa.
4. Lokalni `CvSSharpMomentWindowV1` u ovom okruženju staje na
   `CvSMomentWindowBridgeV1.olean`. Odvojeni kanonski
   `CvSActualMomentWindowJoin2V1` staje na
   `CvSActualMomentWindowJoinV1.olean`.

Dijagnostičke deklaracije namjerno ostavljaju tačne ciljeve otvorenim.
Njihovi izlazi su u `evidence/prior`. Predmemorija pokriva Codexov
provjereni lanac i može se kombinovati s Opusovim analitičkim oleanima
za isti pin. Kreinov nezavisni replay prozora (2/5) je zaseban rezultat.

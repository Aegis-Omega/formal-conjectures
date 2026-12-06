# Prozor 2r ≤ 13/8 (poluširina 13/16) — lokalni nastavak na `0663bb96`

Pin: `Aegis-Omega/formal-conjectures@0663bb96d81a59348246972ee519c86f25f34047`
(dio 3/6 checkpointa `research/rh/checkpoints/20261123_window_l138_v1/`).
Lean 4.33.1 · Mathlib `0df444a` · AEGIS izvori po `research/rh/feshbach_lean_v1/tools/krein_ring_closure.json`
(blob-provjera po modulu). Bez pusha, CI-ja i plaćenih poziva. **Prozor 13/8 NIJE zatvoren. RH NIJE dokazan.**

## 1. Indeks (repo `Aegis-Omega/formal-conjectures`, pin `0663bb96d81a59348246972ee519c86f25f34047`)

| kandidat | putanja (blob) | vrsta | širina 2r / poluširina | status |
|---|---|---|---|---|
| `rh_iff_windows_above_three_fifths` | `checkpoints/20261020_row_budget_bridge/RHWindowL65ExhaustionV1.lean` (`50f43372`) | uslovni most (RH ⇔ ∀L>3/5) | 6/5 / 3/5 | u gitu |
| `rh_iff_windows_above_two_thirds` | `checkpoints/20261026_window_l43/RHWindowL43ExhaustionV1.lean` (`1663d4da`) | uslovni most | 4/3 / 2/3 | u gitu |
| `rh_iff_windows_above_eleven_sixteenths` | `checkpoints/20261031_window_l118/RHWindowL118ExhaustionV1.lean` (`8c80352c`) | uslovni most | 11/8 / 11/16 | u gitu |
| `rh_iff_windows_above_three_quarters` | `checkpoints/20261112_window_l32_v1/RHWindowL32ExhaustionV1.lean` (`b790ed03`) | uslovni most | 3/2 / 3/4 | u gitu |
| `rh_iff_windows_above_four_fifths`, `window_le_four_fifths` | generisani `RHWindowL85ExhaustionV1` (`checkpoints/20261113_window_l85_v1/`, `generated.sha256`) | generisani certifikat + most | 8/5 / 4/5 | README receipt `--trust=0` 111/111 (2026-11-21) |
| `window_L85` | generisani `CvSWindowL85V1` | zatvoren prozor (generisan) | 8/5 / 4/5 | README receipt; ovdje regenerisani `CvSWindowL85V1.lean` (šablon) |
| `window_L12/L65/L43/L118/L32` | `feshbach_lean_v1/`, checkpointi 1020–1112 | zatvoreni prozori | 6/5 … 3/2 | u gitu |
| 13/8 feasibility | `checkpoints/20261114_window_l138_feasibility_v1/` | float ogledalo + egzaktni LDL (sintetičke kutije) | 13/8 / 13/16 | nije Lean dokaz |
| 13/8 dio 1/6 | `0d1e416b756d338476bb42b0ca74915b5b4a3155`: `CvSExpL138V1`, `CvSPrimeFiveV1`, `CvSNodeL138V1` | ručni moduli | 13/8 | u gitu |
| 13/8 dio 2/6 | `727f79932eea1fda395cb87d509d23dd067ad39e`: `CvSTauFarL138V1`, `CvSActualMomentWindowJoin2V1` | ručni moduli / teorem spoja | 13/8 | u gitu |
| 13/8 dio 3/6 | `0663bb96…`: `CvSGramTail2V1` | ručni modul | 13/8 | u gitu |
| 13/8 dijelovi 4/6–6/6 | — | — | 13/8 | **nedostupan izvor**: nema ga ni na jednom refu ni u lokalnim kopijama; nisu sva mjesta otvoriva (Drive ZIP-ovi > 10 MB), pa ovo nije tvrdnja da ne postoji |

Checkpointi poslije 13.11. na pinu: `20261113_*` (8), `20261114_*` (2), `20261116_*` (4), `20261117_*`, `20261121_*` (2),
`20261122_*` (7), `20261123_*` (6). Prozore nose samo `20261113_window_l3925_v1`, `20261113_window_l85_v1`,
`20261114_window_l138_feasibility_v1`, `20261114_tau_second_order_tail_v1` i `20261123_window_l138_v1`.

## 2. Preostali ulazi spoja (`CvSActualMomentWindowJoin2V1.window_of_certificate_gram2_moment`)

Šablon: `CvSWindowL85V1.window_L85` (regenerisan, poziva `window_of_certificate_gram_moment 4 2 (8/5) (8/5)` s `n := 0`, `k := 0`).
Za 13/8 (README feasibility): `M = 5`, `L = 13/8 + 1/100`, `LT = 13/8`, `m = 11/10`, 721 atom (`K = 360`), `κ = 63`, `NP = 8000`, `Tτ = 19`, `ε = 7/5`.

| premisa | šta traži | 8/5 izvor | 13/8 stanje |
|---|---|---|---|
| `hLTM : LT < log (M+1)` | `13/8 < log 6` | `log_five_gt` | dokazivo iz `CvSNodeL138V1.node_big` (`e^13 < 6^8`) — nije još izdvojeno |
| `hcert` | `0 ≤ Wt·(ScertM 5 t − m) + Σ Re 𝓕H + Σ_l 2 Re(d_l (it)^{j_l} e^{itL}) + Wt·s` za sve t | `trace_premises_L85` (ćelije, `k = 0`) | **nema generatora**: rubni članovi `k = 4` nisu nikad portovani; `krein_trace_lp.py` je float LP (scipy nije instaliran ovdje) |
| `hR`, `hT`, `hcpos` | trag ≤ T, `m − T/2π > 0` | `CvSTraceCertL85V1`, `CvSTraceIntegralL85V1` | nema (721 atom, `t* ≥ 1366`) |
| `hTτ` | `|τ_x| ≤ 19` za `|x| > 8000` | `CvSTauFarL85V1` | `CvSTauFarL138V1` (dio 2/6) — postoji |
| τ kutije (ulaz u `hfin`) | `τ_k` za `1 ≤ k ≤ 8000`, širine ≤ 10⁻¹³ (k ≤ 360) | 80 τ modula | **ovaj korak**: kernel provjera portovana, probni blok k = 1…5 prolazi |
| `hfin` | redovi + `gramTail2 … ≤ Brow c` | `CvSRelRow*L85V1` (LDL q = 88, 311 atoma) | nema; q = 92, 719 dimenzija, NP = 8000 |
| `hlow` | `Brow/(2πLT)/(m − T/2π) ≤ 2π·Q` | `hk` iz traga + `Q_nonneg` | slijedi kad postoje `hfin`, trag |
| dijagonala `cvsEntry 5 (13/8) n n`, n ≤ 360 | širine ≤ 6·10⁻¹⁴ | `CvSDiagL85V1` + `CvSHplusK600V1` | nema; K ≈ 1000 |

Prost broj 5 je u konstrukciji zadržan: `CvSNodeL138V1.node_four` (čvor `log 5`), `CvSPrimeFiveV1.w5_bounds` i — ovim korakom —
`ppw 4 · sin(π·16k·log 5/13)` u τ (`CvSTauFastL138V1.primeSum_eq`, `prime_bounds`). Rubni Krein članovi (`k = 4`, `d_l`, `j_l`) ulaze
samo kroz `hcert`; tu još ništa nije generisano.

## 3. Ovaj korak: τ kernel provjera na 13/8 i probni blok

Diff: `modules/CvSTauL138V1.diff`, `modules/CvSTauFastL138V1.diff`, `modules/CvSTauFast2L138V1.diff` (port iz regenerisanih
8/5 modula; regeneracija 8/5 se poklapa s `generated.sha256`: `CvSTauFastL85V1`, `CvSNodeL85V1`, `CvSTraceCertL85V1` OK).
Promjene: `e^{−c_j L} = (e^{−13/16})^{4j+1}` (`CvSExpL138V1`), `ω = 16πk/13` (`aN = 16·pLoN·k`, `Dk = 13·10²⁰`), nove `NE` tablice
(`tools/ne_tables138.py`, egzaktno), `M ≥ 5`, peti prost član.

Komanda: `bash tools/run.sh LOG CvSTau2L138ProbeV1` (= `lean --trust=0 -R <dir> -o out/<M>.olean <src>` po modulu, topološki).
Izlaz (`logs/b3.log`, `logs/b4.log`): zatvorenje 127/127 modula exit 0, 0 `error`, 0 `sorryAx`.

```
'AEGIS.CvSTauFastL138V1.primeSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'AEGIS.CvSTauFastL138V1.prime_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'AEGIS.CvSTauFastL138V1.tauF_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AEGIS.CvSTauFast2L138V1.tauF2_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'AEGIS.CvSTau2L138ProbeV1.tau_box_1' … 'tau_box_5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Tačan tip probe: `theorem tau_box_k {M : ℕ} (hM : 5 ≤ M) : (lo : ℝ) ≤ tau M (13 / 8) k ∧ tau M (13 / 8) k ≤ hi` — isti
`tau M LT x` koji spoj troši (`hTτ`, `crossRow`). Širine ≈ 3.6·10⁻¹⁵; nezavisna mpmath vrijednost (`tools/tau138_ref.py`,
s članom za 5) je u svakoj kutiji. Doprinos prostog broja 5 nije zanemariv (−0.27 već na k = 1).
`leanchecker CvSTau2L138ProbeV1`: exit 0 (`probe/leanchecker.log`).

## 4. Prvi doslovni otvoreni Lean cilj

```lean
theorem AEGIS.CvSWindowL138V1.window_L138 (g : WeilCompactSmoothGV1) (hm : WeilMomentConditionsV1 g) (r a : ℝ)
    (hw : HalfWidthAt g r a) (h2r : 2 * r ≤ 13 / 8) :
    0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2, WeilZeroIndexSummandV1 (WeilAutocorrelationV1 g) rho).re
```

preko `window_of_certificate_gram2_moment 5 (13/8 + 1/100) (13/8) (11/10) …` s `k := 4`. Prva premisa bez izvora po redu
argumenata je `hcert` (trag s rubnim članovima). Zatim `hR/hT`, dijagonala, redovi.

## 5. Šta blokira puni račun ovdje

* `hcert`: generator za ćelije s rubnim članovima ne postoji; to je novi kod, ne regeneracija.
* Redovi: 8/5 (311 atoma, NP = 4000) je imao vrh memorije 14.8 GB; 13/8 je oko 721·8000/(311·4000) ≈ 4.6× više podataka.
  Ovaj kontejner ima 15 GB. Bez dijeljenja podataka redova u manje komade ne staje.
* Puni 2199-ćelijski replay je pauziran (OOM uz paralelni build); nastavlja se od sačuvanih `.olean` (resume u `tools/build.py`).

## 6. Dodatak: bez slacka za |t| ≥ 1090 (Lean, lokalno)

Ulaz: operatorov `ce660623-AEGIS-13-8-no-slack.zip` (sha256 `c567171d…9e16`), `verify-strip.cjs` ponovljen lokalno
(node 22, identičan `cells.csv`); nezavisna mpmath/scipy provjera: min(S − m + B/Wt) = 0.00993 na [1090, 1520],
0.0511 na [1520, 10⁶]; nijedna certificirana rezerva iznad stvarnog minimuma.

```lean
theorem AEGIS.CvSNoSlackL138V1.no_slack {t : ℝ} (ht : 1090 ≤ |t|) :
    0 ≤ Wt t * (ScertM 5 t - 11 / 10) + B t
-- B t = ∑ l : Fin 4, 2 * (dC l * ((I * (t : ℂ)) ^ jB l * Complex.exp (↑(t * (327 / 200)) * I))).re
-- dC = (339177562, −8401510449, 6189869, −1081455987)/10⁹,  jB = (0, 1, 2, 3)
```

To je tačno oblik člana `hcert` iz `window_of_certificate_gram2_moment` sa `k := 4`, `d := dC`, `j := jB`,
`L = 327/200`, `m = 11/10`, `M = 5`, bez šešira (`n := 0`): za |t| ≥ 1090 `hcert` važi sa `s t = 0`.
Moduli: `CvSNoSlackCoreL138V1` (opšte leme: `corr_le_wt`, `P_lip`, `cell_sound`, `tail_sound`, `chain_sound`) i
`CvSNoSlackL138V1` (664 ćelije, 42 `decide +kernel` komada). `--trust=0`: 125/125, 0 grešaka, 0 `sorryAx`;
svi `#print axioms`: `[propext, Classical.choice, Quot.sound]`. `leanchecker`: exit 0 za oba modula.

Otvoreno za trag: slack na |t| < 1090 (`hcert` po definiciji pozitivnog dijela), `hR`/`hT` (integral ≤ T ≤ 0.74119
za κ ≥ 63) s TD za 721 atom, zatim dijagonala, redovi, spoj.

## 7. Donji pojas [0, 1090]: provjera operatorovog ZIP-a (`64a29a3b-…low-band-trace.zip`, sha256 `1e0a56d7…f404`)

`node verify-trace.cjs` lokalno (node 22): identični `result.json` i `cells.csv` (2 981 ćelija, 1 931 aktivna,
`T ≤ 41995346588466994356/10²⁰ < 0.42`).

**Konvencija znaka.** `verify-trace.cjs` računa `B = 2 Σ d_j t^j cs_j(tL)` (LP oblik) s brojevima
`d = (0.339177562, −8.401510449, 0.006189869, −1.081455987)`. Leanov `hcert` je
`2 Re(d (it)^j e^{itL}) = 2(d₀ cos − d₁ t sin − d₂ t² cos + d₃ t³ sin)`. Nezavisna provjera (scipy digamma, 200 tačaka po
ćeliji): u konvenciji skripte 0 ćelija ispod potrebnog slacka; u Leanovoj konvenciji s istim d 2 ćelije
([3, 3.25] s = 0 uz potrebu 0.42; [3.25, 3.5] s = 0.981 uz potrebu 1.105). ZIP je dakle egzaktan certifikat za Leanov
`d' = (0.339177562, 8.401510449, −0.006189869, −1.081455987)` (= LP vektor x). Gornji pojas koristi samo |d|, pa
`CvSNoSlackL138V1` je ponovo izgrađen s d' (125/125 `--trust=0`, `no_slack` `[propext, Classical.choice, Quot.sound]`;
mpmath min na [1090, 1520] = 0.00993). Oba dijela sada koriste isti d'.

**TD.** CSV TD je do 60 % ispod nerezanog ogledala `krein_trace_lp.py`; razlika je potpuno rezanje cos/sin ograda na
[−1, 1] (s rezanjem 0 ćelija ispod ogledala). Valjano, ali Lean port mora rezati (`max (-1)` / `min 1`), jer 8/5
`Cell.cl` iz `sinPiLo` to ne radi.

Lean preostaje: (1) TD modul za 721 atom (port `CvSTraceDistK156V1` → K = 360); (2) ćelijski checker za slack s
Taylorovom ogradom drugog reda za Q = −Σ w cos + B/Wt (dokaz Q(t) ≥ Q(c) − |Q′(c)| r − Q″⁺ r²/2); (3) zbir ≤ 21/50 i spoj s
`no_slack`.

## 8. Donji pojas u Leanu: checker, proba [3, 13/4], tabela, TD proba

Jedna zajednička definicija: `CvSNoSlackCoreL138V1.dR = d' = (339177562, 8401510449, −6189869, −1081455987)/10⁹`,
`B` = suma iz `hcert` (kompleksni oblik). Svi moduli `--trust=0`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`.

* `CvSLowBandDerivL138V1`: `B_eq` (kompleksni `B` iz `hcert` = `cB₀ cos tL + cB₁ t sin tL + cB₂ t² cos tL + cB₃ t³ sin tL`,
  `cB = 2 d' ⊙ (1, −1, −1, 1)`), `Q_eq` (`Q = −P + B/Wt`), `hasDerivAt_Q`, `hasDerivAt_Qd` (eksplicitni `Q′`, `Q″`),
  `taylor_lower` (`f c − |f′ c| r − M r²/2 ≤ f t` iz monotonosti i MVT-a).
* `CvSLowBandCellL138V1`: `centre_facts` (racionalne `QLo ≤ Q c`, `QdLo ≤ Q′ c ≤ QdHi` preko `sinPi_bounds`), `Qdd_le`
  (`|Q″| ≤ MR a b` na `[a, b]`), `Q_even`, `lowOk`, `low_sound`:
  `0 ≤ Wt t (ScertM 5 t − 11/10) + B t + Wt t · s` za `a ≤ |t| ≤ b`.
* `CvSLowBandProbeL138V1`: `cell_3_13_4 : lowOk 3 (13/4) 0 = true` (`decide +kernel`) i
  `no_slack_3_13_4 : 3 ≤ |t| ≤ 13/4 → 0 ≤ Wt t (ScertM 5 t − 11/10) + B t`.
* Cijela tabela (2 981 ćelija, s iz CSV-a): `lowOk a b s` = `true` za sve (`#eval`, `lowband/eval/E0..E5.lean`);
  kernel build tabele još nije pokrenut.
* `CvSTraceTDL138V1` (racionalne TD definicije iz 8/5 na LT = 13/8, K = 360, cos/sin presječeni s [−1, 1]) i
  `CvSTraceTDProbeL138V1` na aktivnoj ćeliji [536, 538]: `constOk K0`, `tdOk (mkCell 536 538)`,
  `CSV ≤ TD_Lean ≤ CSV·(1 + 10⁻⁹)` (TD_Lean = 0.001104733078825, CSV 0.001104733078719). Lean zbir traga mora koristiti
  TD_Lean. Zdravost `trialDist ≤ TD` za 721 atom (port `CvSTraceDistK156V1`) još nije urađena.

`T < 21/50` je i dalje rezultat vanjskog provjerivača, ne Leanov `hT`.

## 9. Trag za 13/8 na novom lancu: `trialDist ≤ TD`, `sum_le`, `hcert` (2026-11-30)

Svi moduli `--trust=0`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`, `leanchecker` exit 0 za
`CvSHcertL138V1` i `CvSTraceSumL138V1` (provjera deklaracija tih modula).

* `CvSTraceDistK360V1`, `CvSTraceCellL138V1` (port `CvSTraceDistV1`/`CvSTraceCellL118V1` na LT = 13/8, 719 atoma, `Fin 721`,
  cos/sin presječeni s [−1, 1]): `cell_sound : trialDist 0 (13/8) V (cfC h138) t ≤ c.TD k` za svaku `TraceFamily (13/8) V`.
* `CvSTraceSumL138V1.all_ok` (`cellOk` za 1 931 aktivnu ćeliju) i `sum_le : sumT Lall ≤ 21/50`
  (`2 Σ (b−a) s TD` s Leanovim TD; 20 komada × 100 ćelija).
* `CvSHcertL138V1.hcert (t : ℝ) : 0 ≤ Wt t * (ScertM 5 t − 11/10) + B t + Wt t * sTab Lall t`: svih 2 981 ćelija
  (i s = 0) prolaze `lowOk`, lanac pokriva [0, 1090), za |t| ≥ 1090 (spoj uključen) `no_slack` s istim `dR`.
* `CvSTraceKappaL138V1.gap_pos`, `kappa_ge_63` za svako T ≤ 21/50.
* Preimenovano radi Codexovog paketa: `CvSTauFastL138LocalV1`, `CvSTauFast2L138LocalV1`; `CvSNoSlackCoreL138V1` više ne
  uvozi τ.

Još nije: `hR`/`hT` kao integralna izjava (`∫ sTab · trialDist ≤ 21/50`, port `CvSTraceIntegralL118V1`), mjerljivost i
ograničenost `sTab`, τ do 8000 (u buildu), `hfin` (Codex: `rowBudget lam c ≤ brow63 5 center c`), završni teorem 13/8.

## §10 Probe završnog teorema 13/8 (trace strana zatvorena, Gram otvoren)

Modul `modules/CvSWindowL138ProbeV1.lean` (`--trust=0` rc=0, `leanchecker` exit 0, bez `sorry`):
- `augment_family_L138 : TraceFamily (13/8) (augment (fun i : Fin 719 => momentAtom (13/8) (center i)))`, `center i = i − 359`
- `augment_cont_L138`, `lt_log_six : 13/8 < log 6` (= `hLTM`), `center_bound : |center i| + 1 ≤ 360` (= `hRι`)
- `window_L138_of_gram`: primjena `window_of_certificate_gram2_moment` (M=5, L=327/200, LT=13/8, m=11/10, n=0,
  d=dC, j=jB, s=sTab LH, B=sMax Lact, T=21/50, R=360, NP=1500, Tτ=19 iz Codexovog `tau_abs_le_after_1500`).
  Preostale hipoteze: `ε>0`, `lam`, `Brow`, `hfin` (NP=1500, Tτ=19), `hlow` (s `11/10 − (21/50)/(2π)`).
- Teorem uzet iz Codexovog `CvSSharpMomentWindowV1` (MANIFEST sha OK); izjava je tekstualno identična pinovom
  `CvSActualMomentWindowJoin2V1` (koji vuče ~300 actual-input literal modula kojih nema u checkoutu).
- Svi `#print axioms`: `[propext, Classical.choice, Quot.sound]`. Prozor 13/8 NIJE zatvoren.

## §11 Gram strana 13/8: hfin i hlow svedeni na jednu matričnu nejednakost

`modules/CvSWindowL138GramV1.lean` (`--trust=0` rc=0, `leanchecker` exit 0 / 53 s, aksiomi samo standardni):
- `Brow := rowBudget lam` (tačni red. budžet, NP=1500, Tτ=19, ε=7/5) ⇒ `hfin` je `le_rfl`.
- `gramTail2_nonneg` (iz `rows_gram_le2`, N=0), `rowBudget_nonneg`.
- `hlow_of_hB`: iz `hB : ∀ c, rowBudget lam c ≤ 63 * lowForm c` + `kappa_ge_63` + (lowForm ≥ 0 iz hB) slijedi `hlow` za ISTI Brow.
- `window_L138_of_hB lam hB …` : jedina otvorena premisa je `hB`.
Trace oleani: 239 sha256 prije = poslije (`logs/gram/trace_olean_{before,after}.sha`).
Otvoreno: `hB` (kernel certifikat matrice 719×719; Codexov certifikat je izvan kernela). NIJE zatvoren prozor.

## §12 Kernel τ boksovi unutar v2 Gram boksova (k ≤ 1500)

`modules/CvSTauV2InclL138V1.lean` (`--trust=0` rc=0 121 s, `leanchecker` exit 0 111 s, standardni aksiomi):
`tau_mem_v2 : 5 ≤ M → 1 ≤ k ≤ 1500 → k ≠ 1295 → k ≠ 1304 → v2Lo k/2^48 ≤ τ_k ≤ v2Hi k/2^48`
(v2 boksovi iz `original-dyadic-boxes.json`, matrica sha `876520105b5e…`). Za k = 1295, 1304 kernel gornja granica
je 1 ulp (2⁻⁴⁸) iznad v2 (550710555283199 vs …198, 1719863887049004 vs …003); ni J = 40 ne spušta je
(sirova gornja granica ≈ …198.21 / …003.20 · 2⁻⁴⁸; ograničenje su π/log enklozure baznih modula). Svih 1500 boksova se sijeku.
Trace oleani nepromijenjeni.

## §13 Dijagonala 13/8 u kernelu (n = 0…360, simetrija za n < 0)

- `CvSDiagL138CoreV1`: `cvsEntry_diag_eq` (M ≥ 5, sve n; prosti stepeni 2, 3, 4, 5), `diagCheck_sound`.
  Koristi Codexove `CvSDiagL138ZeroCoreV1`, `CvSHplusK1200V1`, `CvSTauL138ConstantsV1` (MANIFEST sha OK), kompajlirane
  nad pinovim oleanima.
- `CvSDiagL138DataV1`: 361 v2 boks iz `original-dyadic-boxes.json`; 119 chunk modula `CvSDiagL138D*V1`, svi rc=0.
- `CvSDiagL138V1.diag_mem_v2`, `cvsEntry_diag_neg`; `CvSDiagL138ControlV1.control_n1`. `leanchecker` exit 0,
  aksiomi standardni. v2 dijagonalni boksovi se NE moraju širiti (rezerva ≥ 3 ulp).
- Trace oleani (239) i `CvSTauV2InclL138V1` nepromijenjeni.

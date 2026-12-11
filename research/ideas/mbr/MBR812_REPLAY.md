# MBR §8.12 — nezavisni kernel replay

Datum: 2026-12-07. PR #102, polazni HEAD `148c1e30d868dd0e2d49bcb8ff0c128dc618a38e`.
Ovo je dokaz o recentriranom Type I sektoru, ne dokaz RH.

## Identitet ulaza

| Stavka | Identitet |
|---|---|
| Lean | 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 |
| Mathlib Git HEAD | 0df444a360eaa60ab8c11dca51a86af692955474 |
| MbrPeriodic.lean Git blob | 45a494cf135e164bd32399935ad4db8cde242d6e |
| VortexMobiusResonanceV1.lean Git blob | 1a0b206a95bac7a7f7b7495499fb7457488da008 |
| MbrPeriodicShells.lean SHA256 | fc1cc36dce07537953eb3c89921fb585adbbdaec1015db725653d6e434f7636c |
| MbrPeriodicShells.olean SHA256 | d2b4c68ec7d058a564c2e8ec7cdfe9e5cfc1eef1d6053c7a6188b80cff533e25 |
| MbrPeriodicShells.log SHA256 | a9f9585c06b02ff7ac4aaa6c4d6af547a53cd02727ad5792e1b57d3d504d36c1 |
| checker.log SHA256 (prazan stdout/stderr) | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |

Replay je izvršen u privremenoj izolovanoj Vercel sesiji `sbx_AFkI3LsjMetrYjAY1YwfM9VajC9r`, komanda `cmd_97b79b783bb44f2098d16ba0d660`, iz snapshota `snap_J6g1hHmIj2jH5A20HQjxEg4sE1Kt`; mrežna politika deny-all. Snapshot nije mijenjan. Izvorni moduli preuzeti su na tačnom pinu i Git blobovi su provjereni. Novi modul je primijenjen iz zakrpe SHA256 8f99540b512890dbd79fcb5e941d8a4501e288e0110d24925517563280c99fef.

## Stvarni izlaz komandnog procesa

```
fixed.patch: OK
MbrPeriodicShells.lean: OK
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
=== MbrPeriodic ===
LEAN_EXIT=0 MbrPeriodic
=== VortexMobiusResonanceV1 ===
LEAN_EXIT=0 VortexMobiusResonanceV1
=== MbrPeriodicShells ===
LEAN_EXIT=0 MbrPeriodicShells
fc1cc36dce07537953eb3c89921fb585adbbdaec1015db725653d6e434f7636c  MbrPeriodicShells.lean
d2b4c68ec7d058a564c2e8ec7cdfe9e5cfc1eef1d6053c7a6188b80cff533e25  MbrPeriodicShells.olean
     15 [propext, Classical.choice, Quot.sound]
CHECKER_BEGIN
CHECKER_EXIT=0
a9f9585c06b02ff7ac4aaa6c4d6af547a53cd02727ad5792e1b57d3d504d36c1  MbrPeriodicShells.log
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  checker.log
```

Prvi replay je otkrio pet grešaka u taktici; nakon korekcije sva tri modula prolaze, a olean hash novog modula ponovljen je identično. Linter upozorenja ne tretiraju se kao kernel greške. Konačni kompozitni status procesa nije bio vraćen u trenutku čitanja, ali zasebni eksplicitni izlazni kodovi svih triju Lean komandi i leanchecker jesu, i svi su 0. Nema novih aksioma ni `sorry`.

## Reprodukcija

U okruženju s pinovanim Mathlib cacheom, iz `lake env bash`:

```sh
cd research/ideas/mbr
export LEAN_PATH="$PWD:$LEAN_PATH"
set -e
for m in MbrPeriodic VortexMobiusResonanceV1 MbrPeriodicShells; do
  lean --trust=0 -o "$m.olean" "$m.lean"
done
leanchecker MbrPeriodicShells
```

## Nastavak

- Dokazati jaču pomjerenu ogradu U² umjesto 2U² koristeći razliku jednostranih floor grešaka; §8.14 već navodi papirnu ispravku. Zatim prenijeti istu Abelovu i energetsku strukturu bez mijenjanja postojećih iskaza (očekivana konstanta 576).
- Odvojeno formalizovati asimptotski limit i provjeriti uslove konkretne težine. U ovom modulu konačna energetska nejednakost je LEAN, a little-o posljedica je papir.
- Type II i spektralni rezidual G_X ostaju otvoreni; nema zaključka o RH.

## Nastavak: oštrija konstanta (2026-12-07)

Novi modul `MbrPeriodicSharp.lean` ne mijenja ni jednu ranije dokazanu tvrdnju.
Iz jednostrane greške floor (u [-1,0]) izvodi uniformni pomjereni l1 bound; instanca za Möbiusovu dvostruku sumu daje U². Ista Abelova struktura zatim daje 576 umjesto 2304. Ovo formalizuje papirnu ispravku iz §8.14, ne uvodi novu pretpostavku o μ.

| Stavka | Identitet |
|---|---|
| Roditeljski commit na PR #102 | 0ae65a772e762978d7d399ef210f653db5ff8dcb |
| Git blob izvornog modula | 1c6f04b1714278536847000255fd10264c9b1c89 |
| Izvor SHA256 | 9b697a0fd33c14ca1f35e4949a314b9a02c80967e84cc34516b3266aa62687ca |
| .olean SHA256 | 830f497532334b8f43f69eb0208b7290585277b46410d314e44c72661a00a731 |
| Lean log SHA256 | f592919c18d8473bc3ca475187f0f15eab034dcdc7341d9d90c3ed40e4890ace |
| leanchecker log SHA256 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |

Isto okruženje (Lean 4.33.1, Mathlib pin iz gornje tabele), sesija `sbx_AFkI3LsjMetrYjAY1YwfM9VajC9r`, komanda `cmd_beb8642c40d241c0967110611913`. Direktno očitan izlaz:

```
SHARP_LEAN_EXIT=0
SHARP_CHECKER_EXIT=0
```

Direktno očitan audit: 10 ispisa `[propext, Classical.choice, Quot.sound]`, bez grešaka ili sorryAx u logu. Udaljeni Git blob hash je zabilježen prije gašenja sesije. Izvoz izvora je prekinut gašenjem Vercel sesije (HTTP 410), pa je modul deterministički rekonstruisan iz pinovanog izvora i prethodno provjerenog modula. GitHub create_blob vratio je IDENTIČAN puni Git blob hash; time je potvrđen identitet prenesenih bajtova. Nije korištena neprovjerena varijanta izvora.

Replay nakon gornjih komandi:

```sh
lean --trust=0 -o MbrPeriodicSharp.olean MbrPeriodicSharp.lean
leanchecker MbrPeriodicSharp
```

Sljedeći checkpoint: formalizovati little-o kao limit normalizovane energije za familije U(X), lo(X), hi(X), w_X uz fiksni ε>0 i lo(X)≥X^(1/2+ε)U(X)^2, koristeći postojeći konačni teorem. Provjeriti konkretne pretpostavke o težini. Zasebno istraživati rezidual G_X i ne pretpostavljati potrebnost njegovog dovoljnog uslova. Type II i RH ostaju OPEN.

## Nastavak: asimptotski limit i unimodalne težine (2026-12-07)

Polazni HEAD `784a561b77d5fd831636a86b8aa149e8598b9ac4`. Novi moduli ne mijenjaju ranije dokaze niti uvode pretpostavku o poništavanju Möbiusove funkcije.

- `MbrPeriodicAsymptotic.lean`: `recentredTypeI_normalized_sharp` daje
  E(I')/X² ≤ 576(log X / X^ε)² iz lo ≥ X^(1/2+ε) U², bez dijeljenja s U. `recentredTypeI_energy_ratio_tendsto_zero` i `recentredTypeI_energy_isLittleO` formalizuju stvarni limit i Mathlib little-o za familije U,lo,hi,w koje zadovoljavaju ranije eksplicitne uslove eventualno, uz fiksni ε>0.
- `MbrPeriodicWeight.lean`: `sectorVariation_unimodal_eq` daje tačno TV(w)=2w(m)-w(lo+1)-w(hi) za vrh m∈(lo,hi] i susjednu monotonost na oba dijela. `sectorVariation_unimodal_le_two` izvodi TV≤2 iz 0≤w≤1. `recentredTypeI_energy_unimodal_sharp` prenosi konačnu ogradu 576 bez posebnog TV uslova.

| Modul | Git blob | SHA256 .lean | SHA256 .olean | SHA256 Lean log |
|---|---|---|---|---|
| MbrPeriodicAsymptotic | e01ebe89c841bcf7399e8ed3e429ca200cf29c9b | c0781d2690cafffaddaf3168b85b1fe877c3f5a8ea2f3be80eac4a4c223b3ce3 | f300d6ce5487cf12a40326751a39b54956e30212f6bf1a574244c4ad8f5ef2ee | 25a3bdfa2bd6a1581e31d9d7a25820bd10131d63b9af218aeb6bac496fe63508 |
| MbrPeriodicWeight | 808ece3b7743d33e057ab7a3da742d4a771233f4 | 8da87230ab83331ba347e260167b483fac8aeae79f92195e01db1773303c3540 | 34c475eb9303f9c67a8ffb31e9e1e32f0240bdf0a4b691bab36e20470fdf88d4 | 13b9c49e86df0d540590248f276cdd06b52f55434a9f06226a8545a5f956f850 |

Oba checker loga su prazna (SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855). Direktan izlaz komande `cmd_e1628e00de5a4cfdb6d667fa160f`, sesija `sbx_YazqNRYomblMN3oT8v3lPpUkoya6`:

```
MbrPeriodicAsymptotic LEAN_EXIT=0
MbrPeriodicAsymptotic CHECKER_EXIT=0
MbrPeriodicWeight LEAN_EXIT=0
MbrPeriodicWeight CHECKER_EXIT=0
```

Audit: 4 + 6 ispisanih teorema, svi isključivo [propext, Classical.choice, Quot.sound]. Prvi asimptotski replay otkrio je pogrešan namespace za Mathlib `isLittleO_log_rpow_atTop`; uklonjen je prefiks `Real.`, bez promjene iskaza. Linter savjeti nisu kernel greške. Ponovljeni .olean hashovi prethodnih modula MbrPeriodicShells i MbrPeriodicSharp identični su ranijim zapisima. Izvoz novih izvora preko blokova od 1200 bajtova i GitHub create_blob dao je identične pune Git blobove.

### Okruženje i nastavak bez gubitka rada

Vercel projekt `aegis-evidence-decision-desk`, snapshot `snap_J6g1hHmIj2jH5A20HQjxEg4sE1Kt`, sandbox `mbr-asymptotic-45m-20261207`: 2 vCPU, 4096 MB, timeout 2700000 ms (45 min), deny-all. Trajni sandbox s novim snapshotom odbijen je HTTP 402 (Hobby Snapshots Storage kvota); privremeni timeout 60 min odbijen HTTP 400. Nisu brisani postojeći snapshotovi niti mijenjan plan. Ne računati na beskonačnu sesiju: čuvati provjerene izvore i izlazne kodove na GitHubu, izvoziti prije isteka.

Nakon prethodno dokumentovanog replaya:

```sh
for m in MbrPeriodicAsymptotic MbrPeriodicWeight; do
  lean --trust=0 -o "$m.olean" "$m.lean"
  leanchecker "$m"
done
```

Sljedeći spoj: little-o direktno za unimodalne familije bez eksplicitne TV hipoteze. Konkretna Python bump implementacija nije formalno verificirana; Type II, G_X i RH ostaju OPEN.

## Završni spoj §8.12: unimodalni little-o (2026-12-07)

`MbrPeriodicUnimodalLimit.lean`, `recentredTypeI_energy_isLittleO_unimodal`: za familije U,lo,hi,peak,w koje eventualno zadovoljavaju 2≤X, 0<lo≤2X, hi≤2X, peak∈(lo,hi], 0≤w≤1, susjednu monotonost do/od vrha, i lo≥X^(1/2+ε)U² za fiksni ε>0, vrijedi E(I')=o(X²). TV≤2 se izvodi, nije dodatna hipoteza. Nema izmjena ranijih teorema.

| Stavka | Identitet |
|---|---|
| Roditeljski HEAD | 65a09a40747c4cb9810ab412b00f3fdbd4fcae7c |
| Izvor Git blob | b0f3ad0a7540b75463187a3ffcf265c801ca0166 |
| Izvor SHA256 | 9946ee69ef3e5072eaaf220c75a98c9c86eb20f3266e37fb2dd388ca76c31c72 |
| .olean SHA256 | ae8bd41ef8ba1188427ae9f069b9dfa2754a9e60f7f928d00895023a12292122 |
| Lean log SHA256 | fc09b9fb6f9f3717d775b153f63295858dbdf77bc27b34d0059698353b4716bb |
| leanchecker log SHA256 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |

Ista Vercel sesija, komanda `cmd_b101be03d7d84d65af65feb8e545`. Izlaz:

```
LEAN_EXIT=0
'VortexIdeas.MbrPeriodic.recentredTypeI_energy_isLittleO_unimodal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
CHECKER_EXIT=0
```

Izvor izvezen u dva bloka od 1200 i 272 bajta, Git blob na GitHubu identičan udaljenom pinu. Replay nakon Asymptotic i Weight modula:

```sh
lean --trust=0 -o MbrPeriodicUnimodalLimit.olean MbrPeriodicUnimodalLimit.lean
leanchecker MbrPeriodicUnimodalLimit
```

**Sljedeći otvoreni checkpoint:** (1) egzaktna definicija konkretne glatke težine iz vaughan/v4.py i dokaz unimodalnosti/0≤w≤1 za nju (ne tvrditi da je Python floating-point implementacija verificirana); (2) formalni spoj recentriranog Type I i Type II ostatka s punim MBR detektorom uz egzaktno ograničenje preklapanja; (3) spektralni G_X ostaje aritmetički otvoren, bez pretpostavke o potrebnosti dovoljnog uslova. Ne ponavljati zatvoreni §8.12 replay osim pri promjeni pina. RH OPEN.

## Checkpoint (1) zatvoren: konkretna težina iz v4.py (2026-12-07)

`MbrBumpWeight.lean` definiše težinu iz `scripts/vaughan/v4.py` egzaktno:
`w(d) = ρ(5t(d))·ρ(5(1−t(d)))`, `t(d) = (log d − log lo)/(log hi − log lo)`, `ρ = Real.smoothTransition`
(to je `ramp` iz v4.py; `0.2` je `1/5`). Van `0 < t < 1` jedan faktor je 0, kao eksplicitna nula u v4.py.
Dokazano: `0 ≤ w ≤ 1`; za `4·lo ≤ hi` vrh `⌈lo^{4/5}hi^{1/5}⌉ ∈ (lo, hi]`, rast do vrha, pad od vrha.
Ovo je tvrdnja o realnoj formuli, ne o floating-point izvršavanju skripte.

`MbrBumpLimit.lean`: `recentredTypeI_energy_bumpWeight` (konačna ograda 576 za ovu težinu) i
`recentredTypeI_energy_isLittleO_bumpWeight` (E(I') = o(X²) uz eventualno `0 < lo`, `4·lo ≤ hi ≤ 2X`,
`lo ≥ X^{1/2+ε}U²`). Ranije teoreme nisu mijenjane.

| Stavka | MbrBumpWeight | MbrBumpLimit |
|---|---|---|
| Roditeljski HEAD | 14420ebdfdc177119d4a6abecf830c2704f496e1 | isti |
| Git blob | 5baa2a11518abd585835e6ae14b1f8491849172d | e51efc1e286b004cbfef9df74d8aa3034b9f8faa |
| Izvor SHA256 | 9178ac68e186b1b5e7e74ca1d806448294e40a22f81b56255d3132ff60eb27af | 7923588a7d59a5e42a1dc2a0cdd5f7a2d4eccda52c9521fa58420121927dd2f3 |

Provjera (Claude, lokalno): `lean --trust=0` izlaz 0 za oba modula, `leanchecker MbrBumpLimit` izlaz 0,
`#print axioms`: samo `propext`, `Classical.choice`, `Quot.sound`.

**Okruženje nije pin iz gornjih tabela:** Lean 4.37.0-rc1, Mathlib `31ce06e`. Preuzimanje pinovanog
keša (4.33.1, `0df444a`) nije bilo dozvoljeno u ovoj sesiji. Za ovu Mathlib verziju u lokalnoj kopiji
`VortexMobiusResonanceV1.lean` zamijenjeno je `padicValNat 2` → `multiplicity 2` (Mathlib je
preimenovao API); fajl u repou nije mijenjan. Replay na pinu je otvoren.

**Sljedeći checkpoint:** (2) spoj Type I i Type II s punim MBR detektorom; (3) G_X otvoren. RH OPEN.

## Replay na pinu forka (7. 12. 2026)

Lean 4.33.1, Mathlib 0df444a (`lake exe cache get` u worktree-u forka). Svih 15 modula u `mbr/`
(VortexMobiusResonanceV1, MbrFourier, MbrStep3Sig, MbrStep3, MbrChebyshev, MbrObstruction,
MbrPeriodic, MbrPeriodicShells, MbrPeriodicSharp, MbrPeriodicAsymptotic, MbrPeriodicWeight,
MbrPeriodicUnimodalLimit, MbrBumpWeight, MbrBumpLimit, MbrTypeSplit) kompajlira se bez izmjena,
bez `sorry`; svih 65 `#print axioms` linija = `[propext, Classical.choice, Quot.sound]`;
`leanchecker` izlaz 0 za MbrBumpLimit, MbrTypeSplit, MbrStep3, MbrObstruction, MbrChebyshev.
Zakrpa `padicValNat → multiplicity` treba samo za noviji Mathlib, ne za pin.

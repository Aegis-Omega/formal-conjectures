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

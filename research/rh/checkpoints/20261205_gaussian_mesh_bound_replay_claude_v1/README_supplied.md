# Replay modula RHGaussianMeshBoundV1

`RHGaussianMeshBoundV1.lean` koristi pet direktnih Mathlib importa popisanih u
`IMPORTS.txt`. Njihovi izvori su u `reference/mathlib/`. Lake učitava
tranzitivne ovisnosti prema zaključanim revizijama u `lake-manifest.json`.
`PINS.txt` bilježi Lean, Mathlib i AEGIS pin. Ovaj modul za elaboraciju
koristi samo Mathlib.

## Provjera

Iz raspakovanog direktorija, uz instaliran Elan, pokreni

```bash
sha256sum -c SHA256SUMS
bash replay.sh
```

Skripta gradi potrebne Mathlib importe i pokreće `lean --trust=0` i
`leanchecker`. Ako `PATH` i `LEAN_PATH` već pokazuju na navedeni Lean i
pinovane Mathlib oleane, koristi `bash replay.sh --use-lean-path`.
Raniji stvarni izlazi su u `evidence/`, a novi se pišu u `.replay/`.
U `evidence/compile.log` je puni tip glavne leme i svih osam
`#print axioms` izvještaja.

## Koji paket koristi pinovani iskaz

Referentna kopija `RHExistingProofFusionV1.lean` dolazi s navedenog AEGIS
pina. Njen `rh_iff_prime_only_orbit_eventually_bounded` daje punu
ekvivalenciju između RH i eventualne omeđenosti norme
`primeOnlyOrbitV1 detectingPacket`. Modul u ovom ZIP-u dokazuje prijenos
donje ograde na normalizovani Gaussov pojas. Spektralna verzija pretpostavlja
nepozitivne realne eksponente i omeđenu grešku te daje zajedničku donju
konstantu `D + A` za sve mreže.

Konkretni `gaussianBand` i detektor iz terminala još treba identificirati
u Lean tipu. Ekvivalencija na pinu se odnosi na `detectingPacket`.
Primjena na `realDetectingPacket` traži dokaz veze između konkretnih
orbita ili odgovarajuću ogradu direktno za taj paket. Bezuslovna
aritmetička ograda ostaje otvorena.

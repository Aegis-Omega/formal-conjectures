# AEGIS Ω · procjena s eksponentom 7/6

[Završni teorem](proof/AegisSixthRiemannV1.lean#L49) · [matematički izvod](BOUND.md) · [izvod provjera](KERNEL.log) · [zavisnosti](OBJECTS.tsv)

```lean
theorem seven_sixths_riemannHypothesis : _root_.RiemannHypothesis := by
  exact rh_of_samples sixth_samples
```

**Lokalni rezultat.** `AegisOmega.seven_sixths_riemannHypothesis` ima goli tip iz
`Mathlib.NumberTheory.LSeries.RiemannZeta`. Nema dodatnog argumenta.
Trošak istog potpisanog ostatka je najviše $275fa(\log b)^{7/6}$,
strogo manje od prethodne granice $995fa(\log b)^2$ na dopustivim podacima.
U prethodnom [diskretnom mostu](../../AegisMeshV1.lean) koristi se samo
`rh_of_samples`. Dokaz sada daje njegov ulaz preko
`prime_bound_dense`, uz $x=r^4+1$. Datoteka službenog problema ostaje netaknuta.

**Porijeklo.** Aritmetička konstrukcija, obrt i niz analitičkih lema potiču iz
[čitanog izdanja dokaza Leventa Alpögea koje je pripremio Anthropic](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
Važe [Apache 2.0, NOTICE i atribucije](../../AEGIS1912/upstream).
Ovdje se koristi 796 prilagođenih izvora tog rada. AEGIS ne koristi završni
RH, GRH ili ERH teorem ni prethodnu AEGIS deklaraciju RH. Nezavisnost
se odnosi na završne teoreme. Autorstvo cijele metode i globalna originalnost
nisu predmet ove provjere. Nema zaključka o završetku zasebne Weil/ASTRA rute.

## Primjena bez prepisivanja postojećih modula

Osnovni commit je `1faee9c53210e03c8f256997b5c859c35965bcb4`. Ovaj dodatak
čuva njegov prethodni dokaz. Izmjene s istim imenima pripremaju se u
**odvojenom direktoriju**. Direktno dodavanje svih putanja u isti
`LEAN_PATH` moglo bi učitati stari objekt s ispravnim imenom i pogrešnim tipom.

Potreban je Python 3.11+ i Git. Iz korijena radnog stabla sa sadržajem
tog commita i ovog dodatka, uz lokalni arhiv iz [PINS.json](../../AEGIS1912/PINS.json)
i novu putanju rada, izvori se pripremaju ovako.

```bash
set -euo pipefail
m=$PWD/research/ideas/mbr
p=$m/AEGIS2012/dense
w=$(mktemp -d)
(cd "$p" && sha256sum --quiet -c SHA256SUMS)
python3 -I "$m/AEGIS1912/restore.py" "$ARCHIVE" "$w/base"
python3 -I "$p/replay.py" --ports "$w/base/src" --out "$w/checked"
```

Zadnja komanda provjerava izvor i zatvaranje importa. Provjera alata traži
Lean 4.33.1, reviziju `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` i
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` s navedenim paketima.
Na pinu se provjeravaju binarni programi, dijeljene biblioteke, definicija
cilja, manifest i commitovi paketa.

```bash
python3 -I "$p/replay.py" --ports "$w/base/src" --out "$w/consumer" \
  --checkout "$PWD" --external "$BASE796" --overlay "$DELTA14" --local "$LOCAL32" --execute
```

- `BASE796` je direktorij objekata iz osnovnog izvoza. Uzimaju se samo 782 nepromijenjena.
- `DELTA14` sadrži 14 zamjenskih objekata pod `New/`.
- `LOCAL32` sadrži 29 modula dokaznog puta i tri dodatka. Dodatak
  [subpower_sample](proof/AegisSubpowerV1.lean) zadržava istu primarnu skalu
  i postiže gubitak manji od svake fiksne pozitivne potencije.
- Bez `--execute` nema kompajliranja. Sva tri cachea uz `--execute`
  provjeravaju sažetke i primjenu u `UseSixth.lean`. Za novu gradnju
  izostaviti `--local`, zatim po potrebi i `--overlay` pa `--external`.
  Svaka gradnja traži novu izlaznu putanju. Sve novoizgrađene module
  provjerava `lean --trust=0` i `leanchecker -v`. To može biti skupo.
  Za svježu gradnju bez ijednog od tri cachea i dalje se koriste pinovani
  Mathlib i Lean. Ne porediti binarne sažetke kompajlera druge verzije.

## Evidencija i granice

| Predmet | Utvrđeno |
|---|---|
| Moduli | Promijenjena su 3 vanjska izvora, ponovo provjereno 14 modula. Od 32 lokalna zadržano 9, provjereno 23. Svih 37 ima oba RC 0. Dva vanjska upozorenja o stilu `letI` ostala su u logovima. |
| Cilj | [Primjena](audit/UseSixth.lean.in) i ispis definicije prolaze, aksiomi su samo `propext`, `Classical.choice`, `Quot.sound`. |
| Deklaracije | Od prvog izvoza s 218.431 deklaracijom uklonjeno je 268. Sačuvane 218.163 imaju zatvorene zavisnosti i iste izraze. Provjereno je 261 novih ili zamijenjenih, ukupno 218.424. Ista imena u oba skupa promjena nose 18 direktno promijenjenih izraza i 58 zavisnih. |
| Drugi provjerivač | Izvorni Lean4Lean prihvatio je 256 dodavanja koja s konstruktorima i rekurzorom daju 261 deklaraciju. Provjerena je i jednakost završnog dokaznog izraza. |
| Veza s čistim okruženjem | [BindVII](audit/BindVII.lean.in) je uporedio 218.102 zajedničke deklaracije bez razilaženja tipova ili tijela. Svih 52.533 zavisnosti definicije cilja prisutno. Pet automatski generiranih lema ima različito evidentiran modul zbog redoslijeda učitavanja. Imena su u logu. |
| Presjek | 322 lokalne deklaracije i 718 direktnih ulaza iz `Lib` i `New`. Tranzitivna provjera tih ulaza ne nalazi povratak na AEGIS ili definiciju RH. Završni iskaz i `rh_of_samples` jedine su direktne reference na nju. |
| Negativne kontrole | Sama uslovna lema pada u probi punog cilja. Ubačena zavisnost od RH je prepoznata. Izmjena izlaza u [LineageChain](LINEAGE.json) detektovana je na `ROOT`, red 4. |

Za provjeru relacija koristiti [tpath.py](tpath.py) s izvornim
`AEGIS-1912-Scope.tsv.xz` i direktorijem `Delta` iz paketa dokaza.
Program provjerava sadržaj ulaza prije pretrage. Putanja dokazuje upotrebu
u ovom dokazu. Iz nje ne slijedi nužnost leme za svaku metodu.

```bash
python3 -I "$p/tpath.py" "$SCOPE" "$DELTA" --path \
  --ask New.Data.levelFee_sum --ask New.eventually_exists_dense_data \
  --ask AegisOmega.quadratic_riemannHypothesis
python3 -I "$p/lineage.py" "$AEGIS_OMEGA/verifiable/chain.py"
```

`KERNEL.log` je izvod s komandama i povratnim kodovima. Potpuni zapisi
po modulu i izlazni objekti su u prenosivom paketu. Alati iz `audit/`
učitavaju i upoređuju objekte izvan dokaza. Za novu razliku je izvršen
`leanchecker -v AegisSixthDelta` nad provjerenom osnovom. Raniji
`leanchecker --fresh` odnosi se na prvi izvoz od 218.431 deklaracije.
Ovdje nije rađen drugi puni `--fresh`, udaljeni CI ni nezavisna recenzija.

# Kvadratna ograda za potpisani ostatak

**Lokalno provjereno 20. decembra 2026.** [Završni modul](../AegisQuadraticRiemannV1.lean) daje

```lean
theorem quadratic_riemannHypothesis : _root_.RiemannHypothesis := by
  exact rh_of_samples quadratic_samples
```

Ime je `AegisOmega.quadratic_riemannHypothesis`. Tip nema ulaznih pretpostavki. Vlasnik definicije je `Mathlib.NumberTheory.LSeries.RiemannZeta`. [Provjera primjene](audit/UseQuadratic.log) ispisuje punu tvrdnju o nulama i tri aksioma `propext`, `Classical.choice` i `Quot.sound`. Raniji završni teorem `AegisOmega.riemannHypothesis` iz `a5179d7e` nije u učitanom okruženju te provjere.

## Šta se promijenilo

Na istim dopustivim podacima, uz $L=\log b$, [square_cost](../AegisQuadraticV1.lean) daje $mT\le995faL^2$ umjesto ranijeg $45faL^4$. Procjena je jednostrana. Ista familija nezavisnih slika služi za indeks i kovolumen. [Račun](BOUND.md) daje $995=5+22+2\cdot4\cdot121$. Procjena koristi znak ukupnog ostatka. Pojedinačnim sabircima ne propisuje se znak.

Za svaki prost $d\equiv9239\bmod18480$, $0<\varepsilon<1/100$ i $\beta\ge1/2+3\varepsilon$, [prime_bound_square](../AegisQuadraticSamplesV1.lean) procjenjuje $nR_{18480}(n)$ sa $(7960\varphi(18480)+3)n^\beta$ za svaki dovoljno veliki cijeli $n$. U `quadratic_samples` koristi se $n=r^4+1$. [Diskretna implikacija](../AegisMeshV1.lean) tada prima upravo potreban ulaz. Zaseban [dokaz poboljšanja](audit/AegisQuadraticGainV1.lean.in) kvantificira omjer za sve dopustive izbore na zadanoj skali. [Njegov log](audit/Gain.log) je odvojen jer završna deklaracija ne koristi taj dodatak.

**Autorstvo i doseg.** Geometrijska metoda, lokalni rezultati i dio analitičkih lema potiču iz dokaza Leventa Alpögea, čitljivo izdanje Anthropic, [revizija 72fead10](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207). [Atribucija](../AEGIS1912/upstream/ATTRIBUTION.md), [napomena o izvoru](../AEGIS1912/upstream/NOTICE) i [licenca](../AEGIS1912/upstream/LICENSE) ostaju na snazi. Ovaj zaključak ne preuzima završni RH, GRH ili ERH teorem. Dokaz se metodološki oslanja na taj rad. Ne tvrdimo prvenstvo niti nezavisnu recenziju. Ovdje se ne izvodi zasebna bezuslovna procjena za ASTRA Type II ili svaku Weilovu formu.

## Granica formalne provjere

- [OBJECTS.tsv](OBJECTS.tsv) daje pet ranijih i dvadeset novih modula redom kojim se učitavaju. [CHECKED.log](CHECKED.log) bilježi `lean --trust=0` i `leanchecker -v` za svih 20 novih modula, povratne kodove 0 i 39 ispisa aksioma. Popis importa i stvarne zavisnosti dokaznog izraza mogu se razlikovati.
- [KERNEL.log](KERNEL.log) izdvaja 218.417 deklaracija. Zajedničkih 218.249 tačno odgovara podskupu prethodnog [svježe provjerenog zatvorenja](../AEGIS1912/KERNEL.log). Taj je podskup zatvoren po zavisnostima. Izostavljene su [182 deklaracije](audit/removed.tsv). [168 dodatih](audit/added.tsv) provjerene su i kao `AegisQuadraticDelta`, RC 0. Ovo je inkrementalni replay. `--fresh` se odnosi na prethodno zatvorenje.
- [Scope.log](audit/Scope.log) daje put do konkretnih ulaza. U zavisnostima 661 neposrednog ulaza iz `Lib` i `New` nema ciljne definicije ni lokalnog zaključka. Isti test na kopiji s ubačenim bridom do RH tu je promjenu otkrio. [UseQuadratic](audit/UseQuadratic.lean.in) također provjerava da sama uslovna implikacija nije dovoljna.
- [Prvi pokušaj](audit/BindQ-v0.log) vratio je 1 jer je skripta očekivala barem 49.410 bibliotečkih imena iz starog dokaza. [Korigirana provjera](audit/BindQ.lean.in) vezuje stvarni skup s izvornim deklaracijama. [Rezultat](audit/BindQ.log) daje 49.267 imena u `Lib` i `New`, 218.105 podudarnih referentnih deklaracija, 312 lokalnih i svih 52.533 zavisnosti definicije cilja. Za pet generiranih imena zabilježena su po dva različita vlasnika. [Sirovi tipovi i tijela](audit/Pairs.log) poklapaju se u svih pet parova.
- [LineageChain](LINEAGE.json) bilježi ulaze i otkriva izmijenjen izlaz na `ROOT`, redni broj 4. Za provjeru koristi `python3 -I lineage.py /putanja/do/AEGIS-OMEGA/verifiable/chain.py`. Matematičko opravdanje nose Lean izrazi.

## Lokalna reprodukcija

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Pinovi i SHA](../AEGIS1912/PINS.json) i [obnova vanjskih objekata](../AEGIS1912/HANDOFF.md) su u prethodnom paketu. Ne treba graditi cijeli fork. Radi iz `research/ideas/mbr` uz Python 3.11+, apsolutne putanje i binarne alate odgovarajuće verzije na `PATH`.

```bash
set -eu
sha256sum --quiet -c AEGIS1912/SHA256SUMS
sha256sum --quiet -c AEGIS2012/SHA256SUMS
Q="$PWD/AEGIS2012"
python3 -I "$Q/replay_q.py" --external "$EXTERNAL" --core "$CORE" --cache "$CACHE"
```

`EXTERNAL` sadrži samo 796 vanjskih objekata, `CORE` prvih pet lokalnih objekata, a `CACHE` dvadeset novih. Podrazumijevano se provjeravaju ulazi bez kompajliranja. Ako nema gotovih novih objekata, izostavi `--cache "$CACHE"`. Za izvršenje dodaj `--execute --out "$OUT"` sa svježom izlaznom putanjom. S dostupnim cacheom taj korak provjerava samo primjenu i identitet cilja. Bez cachea gradi i provjerava dvadeset modula prije primjene. Ako su izvori izdvojeni izvan projekta, dodaj `--checkout "$PROJECT"` za pinovani Lean checkout.

Za izdvajanje dokaza u praznom radnom direktoriju koristi `BASE` za provjerenih 32 dijela ranijeg zatvorenja i `XPKG` za biblioteke iz `search_order`, razdvojene znakom `:`. `OUT` i `EXTERNAL` moraju ostati odvojeni od starog završnog modula.

```bash
cp "$Q/audit/DeltaQ.lean.in" DeltaQ.lean
LEAN_PATH="$OUT:$EXTERNAL:$XPKG" lean --trust=0 -j1 --tstack=400000 -DwarningAsError=true --run DeltaQ.lean "$BASE"
sha256sum --quiet -c "$Q/audit/DELTAQ.sha256"
LEAN_PATH="$PWD:$BASE" leanchecker -v AegisQuadraticDelta
```

Za već dostavljeni `AegisQuadraticDelta.olean` sa spiskom `AegisQuadraticDelta.removed.tsv`, umjesto ponovnog izdvajanja može se pokrenuti `RestoreDelta.lean.in` kao `RestoreDelta.lean` s argumentom `"$BASE"`. [Provjera podudarnosti](audit/RestoreDelta.log) daje sedam jednakih obnovljenih dijelova. Preostalih 25 dijelova čita se iz `BASE`.

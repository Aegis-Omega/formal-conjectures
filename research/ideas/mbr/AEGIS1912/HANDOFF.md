# AEGIS Ω · Diskretni aritmetički dokaz

**Lokalno provjeren cilj.** [AegisRiemannV1.lean](../AegisRiemannV1.lean) daje teorem bez ulaznih hipoteza, tipa `_root_.RiemannHypothesis` iz Mathliba. Njegova izjava i term ispisani su u [CHECKED.log](CHECKED.log). Nema preostalog Lean cilja u toj deklaraciji.

```lean
theorem riemannHypothesis : _root_.RiemannHypothesis := by
  apply rh_of_sparse
  apply samples_of_nodes
  intro P D _ _
  exact fourth_power_cost D
```

**Porijeklo.** Ovaj dokaz bitno zavisi od geometrije Leventa Alpögea. Koristi njegove bezuslovne leme iz [izdanja Anthropic](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh) o kratkim i dugim formama, matricama, izboru podataka, prostim sumama i izboru pomoćnog kvadratnog karaktera. Konkretno, ocjena u `span_short_integralRamified_eq_top` već sadrži član $-mT$. AEGIS ovdje daje vlastito poređenje i drugačiji analitički put do nula. Dokaz ne uvozi završni RH, GRH ili ERH teorem. Zavisnost od Alpögeovog geometrijskog argumenta ostaje velika. Ovim ne polažemo pravo na prvenstvo ili samostalno otkriće cjelokupne metode.

[Matematički tekst](PAPER.md) se može čitati bez koda. [Types.log](Types.log) daje Lean tipove ključnih koraka. [PINS.json](PINS.json) fiksira Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, preostale pakete, opcije i ulazne datoteke. Baza je `29d66c658a085b48c63eff21f489d12b32efb1f9`. Naziv grane ne označava HEAD PR-a #102. Nema izmjene službenog fajla u `FormalConjectures/Millennium`, spajanja s glavnom granom ni zahtjeva za novi CI.

## Šta se promijenilo od 903e2305

Prethodni [nedovršeni test](tests/PriceObligation.lean.in) ima sačuvan stvarni [izlaz](NEGATIVE.log). Za iste podatke $D$, uz $x=r^4+1$, ostala je nejednakost $mT\le 45UL$ za $T=$ `D.totalRemainder`, $L=\log b$, $U=faL^3$. U [AegisComparisonV1](../AegisComparisonV1.lean) sada važi za **svaki** dopušteni $D$.

1. `enough_forms` i `span_short_integralRamified_eq_top` daju slike kratkih formi. `indexLe_normalizedPoincare` i `integral_forms_long` kontrolišu istu nezavisnu familiju. Za $0<n\le N$ i $H=$ `D.mainAmount` dobijamo
   $$n(mT)+(N-n)(H+UL)\le N(44L+20\log 3)U.$$
2. Budući da je $H\ge44UL$ i $L\ge40$, član neiskorištenog ranga iznosi najmanje $(N-n)45UL$. Slijedi $mT\le(44L+20\log3)U\le45faL^4$. Usporedba s $faL^5$ iz `New/Reduction/MainInequality.lean`, `star_inequality`, daje strogo manji budžet za $L>45$. Izbor nezavisnih slika slijedi tu konstrukciju. Taj modul i njegova glavna ocjena nisu uvezeni. Dodatak [strict_gain](audit/AegisRelativeCostV1.lean.in) dokazuje $L>45$ na svakom dopuštenom skupu. Za fiksne parametre i $0<\varepsilon<1/100$, na svakom dovoljno velikom cijelom $x$ postoji isti svjedok za `Paid` i za $0\le \max(mT,0)/(faL^5)\le45/x^\varepsilon$. To je usporedba s budžetom pete potencije. [Dodatak je provjeren zasebno](audit/AegisRelativeCostV1.check.log).
3. `node_of_balance` zadržava razliku dvaju ostataka na istim mjestima. `samples_of_nodes` prenosi gornju granicu na čvorove. Uz jednostranu zakrivljenost, `tangent` i `fill` ograniče grešku na $216^2\nu\sqrt n$ između uzoraka, gdje je $\nu=1/\varphi(q)$. Diskretna parcijalna sumacija i korekcija u 1 vode do argumenta s negativnim dijelom reda. `zero_exclusion` i funkcionalna jednačina zaključuju dokaz.
4. `wrong_sign` na istom signalu obara izostavljanje gustine i zamjenu oduzimanja sabiranjem, čak i uz proizvoljan linearni pomak. `opposite_sides` provjerava osjetljivost na kalibraciju. Traži se kontrola potpisane sume. Nema zahtjeva da svi sabirci imaju isti znak.

## Šta je provjereno

| Provjera | Rezultat |
|---|---|
| [8 modula dokaza, 2 kontrole, 13 dodataka](CHECKED.log) | Svaki `lean --trust=0` i `leanchecker -v` vraća 0. 64 izvještaja o aksiomima. |
| [796 vanjskih ulaza](MODULES.tsv) | 796 kompajliranja i 796 modularnih provjera s kodom 0. Za 199 korišteni su prethodni rezultati na identičnim ulazima. 597 modularnih provjera je dodano. |
| [Port](PORTS.sha256.tsv) | Za svaku putanju slijede SHA-256 izvora, prilagođenog izvora i objekta. 459 izvora je nepromijenjeno i 337 prilagođeno. Sve izmjene su u [port.patch](port.patch). |
| [Tačan tip i vezivanje za Mathlib](KERNEL.log) | `Mathlib.NumberTheory.LSeries.RiemannZeta` je vlasnik definicije. U odvojenom uvozu samog Mathliba pronađene su sve 52.533 zavisnosti cilja. Od 168.838 zajedničkih deklaracija nijedna se ne razlikuje prema `Bind.lean`. |
| Zatvorenje dokaza | Izvorni term vodi do 218.431 deklaracije iz 5.325 modula. 32 dijela bez uvoza, indeks sa sva 32 uvoza i bez vlastitih deklaracija. Ponovno čitanje svake deklaracije daje 0 nepodudarnosti. |
| `leanchecker -v --fresh AegisRHClosure` | Iz praznog okruženja, RC 0 za cijelo zatvorenje tog teorema. Trajanje 1.690 s. Cijeli Mathlib i nepovezani kod nisu dio te provjere. |
| Lean4Lean | Izvorna verzija nije završila. Prvi prekid je OOM, drugi je kontrolisani prekid pri 383 MiB preostale memorije. [Zapis oba pokušaja](audit/SECOND.log). Samo kompletan rezultat smije se koristiti za dodatnu provjeru. |
| Negativne kontrole | Uslovni `rh_of_sparse` odbijen je s `TYPE_REJECTED`, RC 1. Četiri namjerno promijenjena ulaza u obnovi su odbijena. |

Provjereni završni ispis glasi

```text
AegisOmega.riemannHypothesis : RiemannHypothesis
'AegisOmega.riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Trag zavisnosti](audit/SCOPE.log) razlikuje tip, tijelo i veze induktivnih deklaracija. Potvrđeno je 17.740 parova iz lokalne tabele. [145 direktnih ulaza](audit/INTERFACE.tsv) iz `Lib` i `New`, među kojima su 53 teorema, vode do 218.164 deklaracije. Ni ta množina ni 217.263 zavisnosti `fourth_power_cost` ne sadrže `RiemannHypothesis`. Definiciju izravno spominju tri lokalne deklaracije. U testnoj kopiji grafa dodana je i uspješno otkrivena lažna veza.

Preklapanje vlasništva ima tačno jedan slučaj. `New.Data.errorUnit.eq_1` materijaliziran je i u `AegisPlacesV1` i u `New.Determinant.Twist.LongForms`. Prva provjera koja je tražila potpuno disjunktne vlasnike stoga je opravdano stala. [Čitanjem dva zasebna objekta](audit/Dual.log) potvrđeni su jednaki tip i tijelo (`Eq.refl`) prije spajanja. Zadržavamo obje informacije o porijeklu. U novom uvozu šest vanjskih korijena i Mathliba, bez AEGIS-a, [uspoređeno je 218.249 deklaracija](audit/ExternalBind.log). Nađeno je upravo to jedno odstupanje vlasnika. Sadržaj svih 218.249 je isti po kriteriju `ExternalBind.lean.in`. Ostaju 182 deklaracije prisutne samo lokalno. [Ispis svih direktnih ulaza](audit/ExternalTypes.log) je dobijen bez lokalnih uvoza.

Iz grafa zaključujemo koje su eksplicitne zavisnosti. Matematički sadržaj uvezenih tvrdnji treba ocijeniti po njihovim iskazima. Ovaj pregled ne odlučuje automatski jesu li dvije proizvoljne tvrdnje logički ekvivalentne. Uz [originalnu licencu](upstream/LICENSE) sačuvani su [NOTICE](upstream/NOTICE) i [izvori](upstream/ATTRIBUTION.md). Formalne provjere odnose se na prilagođene ulaze. Nije dokazana semantička ekvivalentnost svake od 337 prilagodbi sa starim okruženjem.

## Dodatne primjene i granice

- [Proširenje](extensions/AegisDenseComparisonV1.lean) daje procjenu za svaki dovoljno velik realan $x$ uz dodatak $\nu/(4x)$ i `AegisOmega.dirichlet_strip` za svaki modul $m\ge1$, uključujući imprimitivne karaktere u otvorenoj traci.
- [Primitivni karakteri](extensions/AegisPrimitiveV1.lean) daju `AegisOmega.Primitive.generalized_riemann_hypothesis`. Definicija trivijalnih nula i zaglavlje su upoređeni s redovima 74–77 i 83–86 Git bloba `5b1dcd5c46ab4a5f449d7d4a5c5ddce7c89c3542`. Polovi gama faktora tumače se prema Mathlibovoj konvenciji ukupno definisanih funkcija. [Zasebna provjera](audit/primitive.log) obilazi 218.393 deklaracije. Obje rute za karaktere prolaze modularne provjere bez lokalnog završnog RH teorema i bez definicije RH u dosegnutim zavisnostima. Provjera `--fresh` od 218.431 deklaracije pripada klasičnoj RH. Ona ne obuhvata dodatne teoreme o karakterima.
- ASTRA C, odvojeni dodatak, koristi klasični zaključak za primjene na Weilovim paketima. `above_cutoff` pod oba nulta momenta daje raniji prozorski ulaz iz `RHSmallWindowCanonicalJoinV1`. Vraćanje tog rezultata u dokaz RH bilo bi kružno. Nema ekstrapolacije pune širine $13/8$ na proizvoljnu širinu. Za prenosivi dio ASTRA C o kubnom opadanju autokorelacije i uniformnom repu nije potreban ovaj RH teorem.
- Nema ovdje tvrdnje o ERH za sva brojevna polja, vanjskoj recenziji, novom hosted CI-ju ili zatvaranju zasebne ASTRA Type II ocjene. HMKI nije povezan bez potvrđenog izvršnog izvora. [LineageChain](LINEAGE.json) iz AEGIS-a dokumentuje datoteke i provjeru namjerne promjene. Matematičku ispravnost provjeravaju zasebni alati.

## Kako provjeriti bez dupliranja

1. U `research/ideas/mbr` pokrenuti `sha256sum -c AEGIS1912/SHA256SUMS`. Za brzu provjeru puta do leme dostupan je [čitač dokaza](audit/README.md). Za čitanje početi s [PAPER.md](PAPER.md), [CHECKED.log](CHECKED.log) i [KERNEL.log](KERNEL.log). Sačuvati postojeće rezultate kada se ulazi, kompajler i kontekst podudaraju.
2. Za samostalno ponavljanje jezgre dovoljan je preneseni direktorij dokaza i pinovani Lean 4.33.1 na Linuxu x86-64. Potrebna su sva 32 dijela i indeks. Samo modularna provjera praznog indeksa ne provjerava uvezeni sadržaj. Iz tog direktorija koristiti
   ```bash
   set -euo pipefail
   echo 'c9a84a2994d8e3918b283ae20bd9d8a31859c93f57c826ed318bd9e976f4b2f0  logs/SLICE.sha256' | sha256sum -c -
   sha256sum -c logs/SLICE.sha256
   ulimit -s 262144
   LEAN_PATH="$PWD" leanchecker -v --fresh AegisRHClosure
   ```
3. Za obnovu iz izvora koristiti arhivu iz `PINS.json` ili odgovarajući `inputs-796.tar.xz`. Na početak `PATH` postaviti `bin` pinovanog Leana. `F` označava osnovno stablo s potpuno izgrađenim paketima u `.lake/packages`. Iz ovog direktorija
   ```bash
   set -euo pipefail
   python3 -I restore.py "$ARCHIVE" "$EMPTY_PREP" --checkout "$F"
   # Samo pri obnovi od nule. Koristiti drugi, prazan direktorij.
   python3 -I restore.py "$ARCHIVE" "$EMPTY_BUILD" --checkout "$F" --execute
   ```
   Prva naredba provjerava pripremu izvora i pinove. `PINS_OK` ne potvrđuje raspoloživost svih kompajliranih objekata. Druga naredba pristupa ulazima jedan po jedan. Originalne kompilacije i provjere izvršene su u fazama. Integralna obnova pomoću `restore.py --execute` nije još jednom pokrenuta od nule. Negativna proba `PriceObligation.lean.in` je historijska i u obnovi se validira samo njen SHA.
4. `--execute --resume` može preuzeti i stari zapis `--fresh`. Koristiti ga samo za vlastiti prekinuti rad, sa istim putanjama, `context.json` i nepromijenjenim bibliotekama, uključujući `.ir` i `.ir.sig` koje provjera konteksta ne sažima. Tri tekstualne tabele usporediti s izvornim `SLICE.sha256`. Pri sumnji koristiti prazan direktorij. Ne prepisivati prethodni dokaz.
5. Za nove provjere porijekla slijediti [audit/README.md](audit/README.md). Za reprodukciju lanca s izvornim AEGIS-OMEGA `71fb72159d26f7e2709baea738a3ae2d6ea798d9` pokrenuti `python3 -I lineage.py /putanja/do/verifiable/chain.py`. Negativna kontrola mora locirati promjenu u `ROOT`.

Prvi monolitni izvoz zaustavljen je prije iscrpljenja memorije (RC 130). Isti sadržaj izvezen je u dijelovima. Prva istovremena provjera Lean4Lean završila je signalom 9 uz evidentiran OOM. Drugu, uz `MIMALLOC_PURGE_DELAY=0`, prekinuli smo prije iscrpljenja memorije (signal 15). Dokazni objekti su ostali nepromijenjeni. Za ponavljanje odvojiti veliku provjeru od drugih poslova i predvidjeti disk izvan memorijskog sistema. Oznake `--fresh` u ovom izvještaju odnose se na eksplicitno označene opsege.

# AEGIS Ω · Od zajedničkog twista do Dedekindovih zeta-funkcija

Dopuna predaje, 28.12.2026. Izvori, potpisi, dokazi, kontrolni slučajevi i komande su u paketu. Prvi paket, [Mean i Bagua](https://drive.google.com/file/d/1FnjT_9gXIsxQrBqX7svZ0A1wY5qcAnKw/view), ima SHA-256 `13ef0b64b5281b548042c1ba598d8cd329d0006809f68e3c122ba5e7f4d2c52c`. Dva pina imaju zasebna Lean okruženja.

## Popravka fix1

Ova verzija mijenja jedan red izvora. Svjež replay izvorne verzije, iz prazne kopije bez starih `out/` i `logs/`, ne prolazi: `AegisBrauerSeriesV1` se ne kompajlira (`Unknown constant ArithmeticFunction.one_eq_delta`). Ta konstanta je u `Mathlib.NumberTheory.LSeries.Dirichlet`, koji nije u zatvorenju importa otkad `lanes.diff` zamjenjuje `import Mathlib` iz Research Lanes ciljanim importima. Zato se ne gradi ni 20 modula iznad njega, a oni nose 76 od 151 korijena.

Zapisi za `AegisBrauerSeriesV1` i `AegisEtaSevenV1` u izvornom `evidence/logs.json` napravljeni su prije tog sužavanja. `compile.py` ključ računa iz izvora, argumenata i objekata direktnih importa, pa svjež build dobiva isti ključ i preuzima stari zapis.

Promjena: `import Mathlib.NumberTheory.LSeries.Dirichlet` u `src/AegisBrauerSeriesV1.lean`. Skripte, ostali izvori, TauCeti i Mathlib pin su isti.

Iz svježeg builda na Lean 4.37.0-rc1 i Mathlibu `31ce06ea` ponovo su napravljeni `evidence/logs.json`, `evidence/sources.json`, `evidence/Audit*.json`, `evidence/Audit*.log`, `evidence/graphs.sha256`, `evidence/overlay_graph.sha256` i `SHA256SUMS`. U `logs.json` su se ključ ili objekt promijenili za četiri modula: `AegisBrauerSeriesV1`, `AegisBrauerFiniteV1`, `AegisEtaSevenV1` i `AegisEtaResiduesV1`. `evidence/checker_gaps.json` i `evidence/patch/` su iz izvorne verzije.

Uz puni Mathlib, dokaz `AegisERH.EtaRay108.same` koristio je `Real.instStarOrderedRing`, a u svježem buildu ga ne koristi. Zato pet korijena ima jednu konstantu manje nego ranije: `exact_conductor` 74.298, `coefficient` 83.370, `conductor_and_coefficients` 125.091, `eta108_psi` 125.092 i `negative_coefficient` 125.098. U AuditOverlay isto važi za tri od njih. Tipovi (CHECKED_TYPE), aksiomi i moduli korijena su nepromijenjeni.

Provjera ove verzije: iz čiste kopije, `MATHLIB_OBJ=/puna/putanja JOBS=3 bash replay.sh` treba završiti s RC 0 i ispisati `PASS` za sva četiri audita.

## Šta je vezano

| Proizvođač | Potrošač i novi rezultat | Domet |
|---|---|---|
| Mean, identiteti signala i interval na n=0 | MeanJoin.samples → rh_of_samples s jednom selekcijom → mean_riemannHypothesis | 4.33.1. Bez ulaza RH u iskazu. Aritmetička zavisnost od rank_charge u postupku Alpögea i saradnika, formalizacija Anthropic PBC |
| TwistBox.bad_count, ClassSupply.supply, ponderisane kolone | Bagua.weighted_levels, JointTwist.select → AEGIS1912.dirichlet_strip (Lean ime AegisOmega.dirichlet_strip) → DenseJoin.lines | 4.33.1. Izbor je bez Lib/New, cijeli GRH lanac nije. Isti d za konačne redove i sve q koje dijele 18480 u zadanom području |
| DenseJoin.lines | AegisERH.DirichletLZerosOnLine → DenseJoin.quadratic, cyclotomic, abelian i Bagua.through_quadratics | Provjerena primjena na 4.33.1, ne poziva vanjski završni GRH |
| AegisERH.Reduction, TauCeti.Quadratic, devet modula AegisSub iz Scale i TauCeti.ClassFieldTheory.kroneckerWeber | QuadraticStrip.quadratic, PrimeOrbit.commutative i restrict_nonabelian | 4.37.0-rc1, s eksplicitnim h : DirichletLZerosOnLine. Tijelo Reduction preuzeto je iz Research Lanes, uvoz Mathlib zamijenjen je s dva ciljana uvoza. Nema prenosa .olean između verzija |
| Brauer.dedekindZeta_fixedField_mul_eq_of_fixedBy, fiksne tačke i inercija | Bagua.via_six za V₄. BrauerSum.coeff_of_relation → Bagua.binary_brauer → Bagua.factorization | Potpisana jednakost prije primjene bilo kakvog teorema o nulama. Sve maske, svi r≥1 |
| EtaFricke108.c_eq_d, coefficient_trace_exact, S3.weight_ψ_eq_one_iff i conductor_ψ | EtaRay108.conductor_and_coefficients → eta108_psi → pair_hecke, splitting, cubic | Bez GRH. Za sve m, uključujući m=0. Nema uvoza završnog RH/GRH/ERH |
| Fricke, procjena eta-proizvoda, opća formula za Heckeov proizvod | low_margin, low_hecke, cubic_cont, cubic_index, cubic_low | Bez GRH. Na istom faktoru, za sve 0<Re s≤1 i |Im s|≤5/4 |
| Indukcija s cikličnih podgrupa, prosti koraci i primitivni karakteri | PrimeOrbit.product_and_order → threshold → after_abelian | Jednakost za svako brojevno polje bez hfac. Posljednja implikacija čeka ocjenu potpisanog zbira za neabelov dio i h na ovom pinu |

Prvi paket već razdvaja Q17, Q18, TwistEdge i različite aritmetičke ulaze. Nema serijskog spajanja alternativnih verzija Fixed, Mark, Radix, Split ili Sharp. U ovoj dopuni ostavljeni su originalni potpisi Research Lanes. Kompletne tipove prikazuju CHECKED_TYPE u evidence/Audit*.log. Nazivi skraćeni u tekstu stoje pod AegisOmega ili AegisERH.

## Od H64 do stvarnih polja

Neka je L/ℚ Galoisovo i G njegova grupa. Za H≤G posmatramo G/H. Fiksne tačke na dvije konačne porodice takvih skupova određuju iste lokalne faktore ako su njihovi zbirovi jednaki za svaki g∈G. Za prost broj p prvo prolazimo na orbite inercije I, pa brojimo fiksne tačke svih potencija Frobeniusa na tim orbitama. Prosjek preko I čuva jednakost polaznih brojeva. Iz brojeva fiksnih tačaka potencija se indukcijom po dužini dobiva broj ciklusa svake dužine. To uključuje ramificirane proste. Isti multiskup rezidualnih stepena daje iste Bellove redove. Multiplikativnost tada daje jednakost svakog koeficijenta proizvoda. Na Re s>1 apsolutna konvergencija daje jednakost proizvoda. Analitičko produženje daje je za s≠1.

Za G≃(𝔽₂)^r i svaku nenultu linearnu formu ℓ, broj fiksnih tačaka na G/ker ℓ je 2 ako ℓ(g)=0, inače 0. Za g≠1 među svim maskama tačno pola imaju vrijednost 0. Isključenje nulte maske ostavlja 2ʳ⁻¹−1 takvih. U identitetu grupe doprinos je 2(2ʳ−1). Zato regularna akcija zajedno s 2ʳ−2 trivijalnih akcija daje isti zbir. Bagua.all_quadratics je bijekcija s cijelim skupom kvadratnih potpolja.

    ζ_L(s) ζ(s)^(2ʳ−2) = ∏_{ℓ≠0} ζ_{L^ker ℓ}(s).
    ζ_L(s) = ζ(s) ∏_{ℓ≠0} L(s, χ_disc(L^ker ℓ)).

Drugi red se dobije skraćivanjem na Re s>1, gdje je ζ≠0, pa primjenom jedinstvenosti nastavka. Važi i u nulama. Za r=6 postoje 63 polja, a eksponent u prvom redu je 62. Uklanjanjem ma koje nenulte maske gubi se tačno 2 pri g=1, prema missing_mask. Nema oslanjanja na tabelu do r=6.

## S₃ i Eta108

K je polje cijepanja X³−2, F njegovo kvadratno potpolje, E=fixedField GC2 kubno potpolje. Koristimo stvarni karakter S3.ψ. Izvor za ideju generatora i ulaznih podataka je [AEGIS bilješka od 17.12., §3–4](https://drive.google.com/file/d/1z0NrxS3rP8mLgSUqWpyic4I6-C9ASuH3/view) s otiskom `dac91546b15632c9e5c7347c93a82e5f3b226c36e5db9978967bc8a3780dab6a`. Staru datoteku EtaRay108 s ovim dokazom nisam identificirao u dostupnim izvorima. Ovdje je provjereno novo izvođenje iz postojećih S3 i eta modula.

Za θ²=−3 i r³=2, u=−θ/(1+r) ima moničan polinom X³+θX²−3X−θ. Vrijednost δ njegove derivacije u u zadovoljava δ(r+1)=−3r² i δ³(−(r²+r+1))=36. Iz toga slijedi 36∈𝔇³ za relativnu diferentu. Normiranjem i formulom za diskriminantu i konduktor dobiva se da konačni konduktor dijeli (6). Primarni element 2+3ω norme 7 te kubni Frobenius i jedinice isključuju stroge djelioce. Konačni dio konduktora je (6). Bijekcija normnih vlakana s primarnim predstavnicima, tri preostale klase i konjugacija tada daju za svaki m

    c(m) = ∑_{N𝔞=m} ψ(𝔞) = ∑_{N𝔞=m} ψ²(𝔞).

Sume su po idealima. Simetrični trag ima faktor 1/2. Pri m=7 normalizirani koeficijent je −1. Pun trag bi dao −2. Za m koji nije 1 modulo 6 koeficijent je nula. Ovo otkriva i gubitak predznaka i pogrešnu normalizaciju.

Neka su a=2π/√108, φ=EtaFricke108.φ, M(s)=mellin φ s i Lη(s)=a^s M(s)/Γ(s), gdje se koristi cijela recipročna gama-funkcija. Oba Heckeova nastavka jednaka su Lη. Za s≠1 vrijedi

    ζ_K = ζ_F · Lη²,       ζ_E = ζ · Lη.

Predznak drugog identiteta fiksira se na pozitivnoj realnoj osi. Na svim realnim σ, M(σ)>0. Za 0≤σ≤1 napišimo w(t)=t^(σ−1)+t^(−σ). Frickeova funkcionalna jednačina daje

    Re M(σ+iτ) = ∫₁^∞ w(t) φ(t) cos(τ log t) dt.

Iz izvornog beskonačnog proizvoda slijedi 0,9 exp(−at) ≤ φ(t) ≤ exp(−at) za t≥1. Koristimo log² t ≤ 2(t−1)/3. Za |τ|≤5/4 je 1−cos(τ log t) ≤ 25(t−1)/48. Oduzimanjem gubitka od pozitivnog dijela dobiva se donja ograda (25/48)w(t)(b−t)exp(−at) uz b=341/125. Kako w opada, s obje strane b smijemo zamijeniti w(t) sa w(b). Tako ostaje potpisani integral s negativnim repom, a računa se tačno

    Re M(σ+iτ) ≥ (25/48) w(b) exp(−a) ((b−1)a−1)/a² > 0.

Posljednji znak dolazi iz a>3/5. Pri lažnoj cijeni a=1/2 taj je faktor negativan. Navedeno je uniformni dokaz na kontinuumu, bez numeričkog uzorkovanja. cubicStep.cont=Lη² i cubic_index povezuju ga sa stvarnim korakom općeg proizvoda.

Uz DirichletLZerosOnLine, i za K i za E ostaje doslovno isti P3 ulaz (EtaRay108.after_dirichlet)

    ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 5/4 < s.im → mellin EtaFricke108.φ s ≠ 0

Bez Dirichletovog ulaza, EtaRay108.frontier zadržava i DedekindERH F. Uklanjanje donje poluravni koristi kompleksnu konjugaciju, a lijeve polovine trake Frickeovu simetriju. Visine iznad 5/4 ostaju otvorene.

## Proizvoljno brojevno polje

Za konačno K/ℚ neka je N normalno zatvorenje, D=[N:ℚ]. Teorem PrimeOrbit.product_and_order bira konačnu cjelobrojnu funkciju a prije izbora s. Svaki korišteni i je abelovo proširenje Lᵢ/Eᵢ prostog stepena pᵢ s [Lᵢ:ℚ] koje dijeli D, uz netrivijalni karakter χᵢ njegove Galoisove grupe. Sᵢ je proizvod stvarnih Heckeovih redova ray(χᵢʲ) za 1≤j<pᵢ. Ti su karakteri primitivni, reda pᵢ. Pᵢ je zajednički meromorfni nastavak tog proizvoda.

    (ζ_K(s)/ζ(s))^D = ∏ᵢ Sᵢ(s)^aᵢ                                   za Re s>1
    D (ord_s ζ_K − ord_s ζ) = ∑ᵢ aᵢ ord_s Pᵢ = gain(a,s)           za svaki s∈ℂ

**Dokaz.** Za H≤G=Gal(N/ℚ), indikator H je cjelobrojna kombinacija indikatora cikličnih podgrupa. Uzmemo njihovu uniju unutar H i koristimo da su presjeci opet ciklični. Prosječenjem po konjugatima i množenjem sa |H| dobivamo ∑ a_C fix_C(g)=|H|fix_H(g) i ∑ a_C=|H|. Prebacimo negativne koeficijente na drugu stranu i primijenimo zakon fiksnih tačaka. Višestrukosti u obje porodice su dozvoljene. Račun istovremeno vodimo u grupi nenultih vrijednosti na Re s>1 i aditivnoj grupi redova na ℂ.

N/N^C je ciklično. Razlaganje na korake prostog stepena je konačna indukcija. Za svaki takav korak efg=p izdvaja tri lokalna slučaja. Kod cijepanja sve vrijednosti su 1. Kod inercije sve p-te potencije primitivnog korijena daju 1−Y^p. Pri ramifikaciji netrivijalne lokalne težine se poništavaju. Množenjem lokalnih redova dobivamo Sᵢ=ζ_Lᵢ/ζ_Eᵢ na Re s>1. Zajednički nastavak Pᵢ ima isti germ na probušenoj okolini svake tačke kao količnik nastavaka. Odatle slijedi druga jednakost, uključujući moguće polove. Pošto |H| dijeli D, primijenimo formulu prvo na stabilizator K, zatim na G i oduzmimo. Ovo daje jedne iste težine za obje jednakosti.

Pristup ne koristi podrazumijevanu vrijednost nedokazanog individualnog nastavka kao detektor nule. Nastavlja se proizvod svih faktora jednog koraka. Za s=1 javlja se kontrola at_one. Ostavimo li ζ u nazivniku, zbir je nula. Ako izbacimo tu ζ, red brojnika pomnožen sa D je strogo negativan.

Kad je s≠1 i ζ(s)≠0, nula ζ_K je ekvivalentna pragu gain≥D. Na 4.37 DirichletLZerosOnLine isključuje racionalni član izvan srednje linije u traci. Za korak s Lᵢ/ℚ abelovim oba su polja abelova nad ℚ. AegisSubEmbedded daje faktore nakon ulaganja Kronecker–Weber. Primjenom postojećeg erh_of_factorization oba reda postaju nula. Zato u residual ostaju samo koraci s neabelovim Lᵢ/ℚ. Jedan dovoljan i u ovom kontekstu ekvivalentan ulaz za after_abelian glasi

    ∀ s : ℂ, OffLine s → residual a s < degree K

Ova nejednakost nije dokazana. Dovoljan je zbir, dopuštena su poništavanja. Ne traži se znak pojedinačnih faktora. Izvedena je faktorizacija i eliminacija abelovog dijela uz eksplicitni ulaz. Nema proglašenja opće ERH, holomorfnosti svih Artinovih L-funkcija ili nezavisne RH. Brauerova i Artinova indukcija su klasični postupci.

## Izvori i provjera

* Research Lanes `f6513ca2d10dd5d9eca3c33e8d813bb611799229`, direktorij [erh-cyclotomic](https://github.com/Aegis-Omega/Aegis-Omega-aegis-research-lanes/tree/f6513ca2d10dd5d9eca3c33e8d813bb611799229/erh-cyclotomic). Izvorni blobovi, SHA-256 i prilagodbe su u original/, evidence/laneidx.json i lanes.diff. Devet datoteka original/Scales potvrđeno je prema sources.tar.xz u [AEGIS-Scale-957.zip](https://drive.google.com/file/d/1Yj3764hFe5MJXQ5IcqVt_DcX5OdsW30U/view), otisak `fdd1ba7a70282f7f48c5d5ffc3775a7798627aec3169ca8ca37f6b97900a2dc0`. Vidjeti evidence/scales.json i scales.diff.
* Lean 4.37.0-rc1 `0b77e12952ad39077d80d8bd6b66d601f225c321`, Linux. Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. TauCeti `1fb0789b2d6f20cffded6f99a9f4739c45dbb791`. Izvorni isječak TauCeti je u tau-source.tar.xz. Verzije i licenca su uključene. SHA-256 preuzetog codeload arhiva TauCeti je `8cfc0b116e75945854bde6bbc87a7c1f8d49b64d52263f17e6032feea2456945`. Ne učitavati .olean iz prethodnog paketa.
* Na originalnom TauCeti pinu prolazi 2.215/2.215 kompilacija --trust=0 s upozorenjima kao greškama. 75/75 AEGIS i Research Lanes modula prolazi leanchecker -v i 2.139/2.140 izvornih TauCeti modula. Na privatnoj lemi exists_relBrInfl_eq_layerInv_eq modula TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified zaustavljen je dodatni checker radi memorije (SIGTERM, Python RC −15). Reprodukcija s ograničenjem heartbeats lokalizuje zastoj. To ne mijenja RC izvorne kompilacije.
* U zasebnoj varijanti `explicit.patch` izdvaja dokaz za L≤M prije specijalizacije na dva neramificirana sloja. Za zamjenski modul kompilacija i leanchecker -v imaju RC 0. Javni .olean i .ir su bajt-identični, .olean.private i .olean.server nisu. BindTau.lean čita obje verzije, poredi importe, svih 52 ranija tipa i tijela. Promijenjen je dokaz jedne privatne leme i dodana je jedna privatna lema. Jedini direktni potrošač koristi public import. Drugih 2.214 potvrda odnosi se na nepromijenjene objekte. Nema druge potpune kompilacije.
* Tri izvorna pregleda tipova i dokaza imaju 151 imenovani korijen, svi s aksiomima unutar propext, Classical.choice i Quot.sound. Dodatno su na varijanti s izmjenom prošli svih 65 korijena s putem do modula u grafu importa. Stvarni konus proširen je za jednu konstantu u njih 51. U 14 ostalih broj je isti. Ništa od ovoga nije potpuni --fresh nad Leanom i Mathlibom. Ne preuzima se vanjski završni teorem iz OAI ili iz Alpögeovog paketa. Posebna zavisnost starijeg pina izložena je u prvom paketu.
* evidence/logs.json veže ispis, RC, komandu, javni objekt, dijelove i izvor za svaki modul. evidence/checker_gaps.json čuva izvorni prekid. evidence/patch sadrži alternativnu potvrdu. Audit*.json sadrži putanje, hash sortiranih imena i broj konstanti za svaki prijavljeni korijen. Audit*.log sadrži kompletne tipove. Hash imena služi za otkrivanje promjena, dokaz prihvata kernel.
* Za čitanje već izdatih potvrda dovoljni su `sha256sum -c SHA256SUMS` i `python3 -I verify.py`. Ove dvije komande ne pokreću Lean. Za nezavisno izvršenje iz čiste kopije na Linuxu koristiti izvorni Lean i pripremljeni Mathlib cache tog pina. `MATHLIB_OBJ` treba biti apsolutna putanja do direktorija s objedinjenim sadržajima .lake/build/lib/lean iz Mathliba i zavisnosti. evidence/objhashes provjerava sve potrebne objekte. Priloženi su i modul → ltar i SHA-256 ulaznih ltar arhiva. Pokretanje `MATHLIB_OBJ=/puna/putanja JOBS=1 bash replay.sh` kompajlira originalne module i izvršava 2.214 modularnih provjera plus posebno provjerenu varijantu jednog modula. Namjerno izbjegava novi prekid na neizmijenjenom originalu. Njegova izvorna komanda je `leanchecker -v TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified` s LEAN_PATH iz skripte prije uključivanja correction/.
* Komandama `python3 -I compile.py IME` i `python3 -I check.py IME` iz pripremljenog direktorija biraju se pojedinačni moduli. `roots` navodi pet ulaza koji pokrivaju cijelu isporučenu zatvorenost. Skripte čitaju izvorne datoteke, ne pokreću udaljeni CI i ne pišu u Git.


Ako je puni Mathlib cache raspakovan u standardnim Lake direktorijima, iz korijena paketa se može izgraditi lokalni imenik simboličkih veza naredbom `python3 -I flat.py /putanja/do/mathlib /novi/direktorij`. Skripta prihvata samo fajlove s očekivanim SHA-256. Zatim se putanja do novog direktorija predaje kroz MATHLIB_OBJ. Replay traži bash, Python 3.11+, GNU tar s xz, GNU cp i patch. U paketu nisu binarni alati niti Mathlib objekti.

Dijagnostički Limited.lean potiče iz Lean.Replay i LeanChecker na navedenom pinu. Dodano je mjerenje trajanja i lokalni limit od 10.000.000 otkucaja za identifikaciju skupe deklaracije. Njegov rezultat nije dokazni PASS. Dokazni prolaz zakrpe dolazi od neizmijenjenog leanchecker-a.

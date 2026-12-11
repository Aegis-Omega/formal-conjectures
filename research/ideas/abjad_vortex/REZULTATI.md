# Abjad / vortex mod 9 u vlastitim terminima — rezultati (Claude, 2026-12-06)

Metoda: ideja se ispituje kroz svoj prirodni dom ((Z/9)ˣ, Dirichletove L-funkcije mod 9, Heckeovi karakteri Q(√−3)),
**ne** kroz Weilovu kvadratnu formu. Oznake: LEAN = `lean --trust=0` + leanchecker, aksiomi samo propext/Classical.choice/Quot.sound;
NUMERIKA = Python/mpmath, nije certificirana intervalima.

## LEAN — `VortexMod9V1.lean` (Lean 4.33.1, Mathlib 0df444a3)
- Ciklus 1→2→4→8→7→5 = potencije 2 mod 9, period 6; heksadski razredi = jedinice mod 9 (2 je primitivni korijen).
- Jedini prost u trijadskim razredima je 3. Parne pozicije ≡ 1 mod 3, neparne ≡ 2 mod 3.
- Beskonačno mnogo prostih na svakoj poziciji ciklusa (Mathlibov Dirichletov teorem).
- D36: P = 28x, Q = 9x idempotenti, P+Q = 1, PQ = 0, D⁶ = P, D³ = −P, period 6 nakon 2 koraka; (Z/36)ˣ: 12 elemenata, eksponent 6.

## NUMERIKA
1. `scripts/primes_orbit.py`: π(x;9,a) do 10⁸ jednako raspoređen po ciklusu. Neparne pozicije {2,8,5} vode za sve proste do 10⁸ — klasični Čebiševljev efekt mod 3, ne novi fenomen.
2. `scripts/lz2.py`, `scripts/locate.py`: primitivni χ mod 9 (red 6 i red 3), 1 < t < 100: 63/63 nula na kritičnom pravcu.
   Kontrola f = L(s,χ) + ε(χ)L(s,χ̄) (ista funkcionalna jednadžba, bez Eulerovog produkta): 61/63 na pravcu, izvan: 0.6216 + 77.5449i (red 6), 0.7372 + 85.9292i (red 3).
3. `scripts/hecke.py` (krivulja E: y² = x³ + 1, korisnikova „snowflake”):
   - a_p = 0 za sve p ≡ 2 mod 3 (p < 3000) = neparne vortex pozicije su supersingularne.
   - Za p ≡ 1 mod 3, primarni π (π ≡ 2 mod 3): a_p = Tr(u·π), u ∈ μ₆ jedinstven (0 dvosmislenih do 20000);
     u je **potpuno određen s π mod 2**: (A,B) mod 2 = (0,1) → e^{iπ/3}, (1,0) → −1, (1,1) → e^{5iπ/3}. Dakle ψ(π) = −χ₂(π)·π, χ₂ kubni karakter od (Z[ω]/2)ˣ.
   - u je **neovisan o vortex poziciji p mod 9** (jednolika raspodjela na pozicijama 0, 2, 4).
4. `scripts/twist.py` (y² = x³ + D, omjer u_D/u_1, p < 8000):
   - D = 9 i D = −3: omjer (kubni) je funkcija od π mod 9 u Z[ω], ali **nije** funkcija od p mod 9.
   - D = −27: omjer ≡ 1 (3-izogenija). D = 2, 3, 12: sekstični, nije određen s π mod 9.

## Zaključak (Claudeova strana)
- Racionalni vortex (p mod 9) i Heckeov karakter snowflake krivulje su **ortogonalni**: prvi je karakter oblika χ∘N, drugi ima beskonačni tip π ↦ π i vodič iz 2.
- Struktura mod 9 ulazi u snowflake obitelj samo kroz Z[ω] (kubni ostatak od 3 = funkcija π mod 9), ne kroz racionalni ciklus.
- Zajednički objekt obje ideje: L(E ⊗ χ_vortex, s) = L(s, ψ·(χ∘N)). Njegova GRH je opet RH-tip tvrdnja; ništa ovdje ne dokazuje RH.
- Hipoteza „vodič 36 = D36” zasad je samo podudaranje prostih 2 i 3; vodič dolazi od χ₂ (mod 2) i normalizacije kod 3, ne od ciklusa x ↦ 2x mod 36.

## 5. L(E⊗χ) mod 9, E: y² = x³ + 1 (2026-12-06, NUMERIKA, mpmath 40 znamenaka, nije certificirano)
Skripte: `scripts/twist/`. a_p iz brojanja točaka; a_2 = a_3 = 0.
- **Funkcionalna jednadžba** (θ-test F(1/y) = ε y² H(y), y ∈ {1.07, 1.2, 1.35}; odstupanje ≤ 1e-16):
  - k = 0 (sama E): N = 36, ε = +1.
  - k = 3 (kvadratni χ₋₃): N = 36, ε = +1. Koeficijenti su identični onima od E (CM po Q(√−3)).
  - k = 2, 5: N = 324 = 4·3⁴, ε = e^{−2πi/9}.
  - k = 1, 4: N = 324 = 4·3⁴, ε = e^{+2πi/9}.
  - Zbog CM-a, šest karaktera mod 9 daje samo E i jedan konjugirani par novih L-funkcija.
- **Nule za |t| < 30, k = 2:**
  - Princip argumenta na pravokutniku [−2, 4] × [−30, 30] daje 66 nula; promjena predznaka Z(t) na Re s = 1 također daje 66. Sve su na pravcu.
- **Kontrola** D = Λ + εΛ_dual (ista funkcionalna jednadžba, bez Eulerovog produkta): 66/66, također sve na pravcu.
  - **Test u ovom prozoru NE razlikuje** pravu L-funkciju od kontrole. Kod stupnja 1 i vodiča 9 nule kontrole izvan pravca pojavile su se tek kod t ≈ 77.
- **Zajedničke nule L(E⊗χ) i L(E⊗χ̄)?** Nema ih. Profinjeni parovi koji su na mreži od 0.05 izgledali isto razlikuju se za 0.004 do 0.65.
- Prvi pokušaj s float koeficijentima dao je lažnih „8 nula izvan pravca”. Uzrok je kraćenje od oko 10²⁰ u zbroju Γ(s, x) članova, pa je preciznost koeficijenata nužna.

## 6. Vortex položaj od p i od traga a_p (2026-12-06)
Na rascijepljenim prostim brojevima (p ≡ 1 mod 3) krivulje y² = x³ + 1 piše se p = a² + 3b², a ≡ 1 mod 3, a_p = 2a. Ispitano za p ≤ 10⁷ (332 194 prostih brojeva).
- **Zabranjeni par (LEAN, `VortexTraceV1.lean`, `forbidden`):** p ≢ a² + 6 (mod 9).
  - Vortex klasa od p isključuje jednu vortex klasu od a_p/2: p ≡ 1 → a ≢ 7; p ≡ 4 → a ≢ 4; p ≡ 7 → a ≢ 1.
  - Preostale dvije klase od a dolaze u omjeru 1 : 2. Tablica u `scripts/bias/bias.py`.
- **Most prema generatoru vortexa:** p ≡ a² (mod 9) ⟺ 3 ∣ b ⟺ 2 je kubni ostatak mod p.
  - Numerički: 0 nepodudaranja na 332 194 prosta broja.
  - Lean: konačna provjera `gauss_table` za svih 45 rascijepljenih prostih 7 ≤ p < 500, plus `split_iff_zmod`.
  - Opći dokaz je Gaussov teorem (p = x² + 27y² ⟺ 2 je kub mod p). Klasičan je, ovdje nije formaliziran.
- **Raspodjela Heckeovih kutova po klasama p mod 9:** momenti 2cos(kθ), k = 1, 2, 3, 6, sukladni su s jednolikom raspodjelom unutar ~1.2 standardne greške. Bias Σ λ_p log p/√p / log x varira bez stabilnog razlikovanja među klasama.
- **Ocjena:** ovo je točan i provjerljiv zakon izrečen u terminima ideje. Matematički je klasičan (CM: 4p − a_p² = 3·(2b)², plus Gaussova kubna teorija). Novost je u tome što vortex dinamika ×2 mod 9 sama čita kubni karakter broja 2 iz para (p mod 9, a_p mod 9). RH se ne dira.

## 7. Vortex čita kubne karaktere svojih vlastitih prostih brojeva 2 i 3 (2026-12-06)
Pitanje: za koji modul M je „q je kub mod p” funkcija para (p mod M, a_p mod M)? Ispitano na 108 338 rascijepljenih prostih p ≤ 3·10⁶ (`scripts/bias/levels.py`, `levels2.py`).

| q | iz (p, a_p) mod M | iz Heckeovog generatora (a, b) mod M | pravilo (p = a² + 3b², a ≡ 1 mod 3) |
|---|---|---|---|
| 2 | da, M = 9 | M = 3 | 3 ∣ b |
| 3 | da, M = 81 = 3⁴ | M = 9 | 9 ∣ b·(a² − b²) |
| 5, 7, 11, 13 | ne, ni za jedan ispitani M (do 27q, 9q², 36q) | M = 3q | kubni zakon reciprociteta |

- **Lean (`VortexTraceV2.lean`):** konačna provjera pravila za 2 i 3 na svih 45 rascijepljenih prostih 7 ≤ p < 500. Prošlo je `lean --trust=0` i leanchecker; jedini aksiom je `propext`.
- **Objašnjenje (klasično, kubni reciprocitet):** kubni karakter od q ovisi o π = a + b√−3 modulo 3q, s predznakom od b vezanim zajedno modulo 3 i modulo q. Par (p, a_p) daje samo b², a time posebno predznak mod 3 i posebno mod q. Za q = 2 i q = 3 nema drugog faktora, pa vezani predznak ne treba. Za q ≥ 5 se gubi.
- **U terminima ideje:** vortex pogled (p mod 3^k, a_p mod 3^k) vidi kubnu prirodu točno svojih prostih brojeva: generatora 2 (razina 3²) i trijadskog 3 (razina 3⁴). Za sve ostale proste brojeve je slijep. Matematika je klasična. Novo je samo da je ova karta izvedena i provjerena iz ideje.

## 8. D36 i torzija: vortex zakon je 3-torzija snowflake krivulje (2026-12-06)
- **Lean (`VortexTorsionV1.lean`, `lean --trust=0` + leanchecker, standardni aksiomi):**
  - `tripling_x`: za točku na y² = x³ + 1 (polje, 2 ≠ 0, 3 ≠ 0, y ≠ 0) vrijedi 3P = O ⟺ x·(x³ + 4) = 0.
  - `cube_neg_four_iff`: −4 je kub ⟺ 2 je kub.
- **Spoj dviju ideja:** E(F_p) ima punu 3-torziju ⟺ 2 je kub mod p ⟺ p ≡ (a_p/2)² (mod 9).
  - Vortex zakon (Abjad) je 3-torzija snowflake krivulje.
  - Opći korak „2 je kub ⟺ 3∣b” je Gaussov teorem; u Leanu je samo konačna provjera za p < 500.
- **Kriterij torzije (CM):** E(F_p)[m] ≅ (Z/m)² ⟺ Frobenius α = (a+b) + 2bω ≡ 1 (mod m) ⟺ m ∣ 2b i m ∣ a+b−1.
  - Provjereno grubom silom (zbrajanje točaka) za m ∈ {2, 3, 4, 6, 9, 12, 18, 36} i svih 177 rascijepljenih p < 2500: 0 nepodudaranja.
- **Koja razina M čita punu m-torziju iz para (p mod M, a_p mod M):**

| m | udio prostih s punom m-torzijom | najmanji ispitani M |
|---|---|---|
| 2 | 1 | 9 |
| 3, 6 | 1/3 | 9 |
| 4 | ≈ 1/4 | 24 |
| 12 | ≈ 0.083 | 72 |
| 9, 18 | ≈ 0.037 | 81 |
| 36 | ≈ 0.009 | 648 = 8·81 |
| 8 | ≈ 0.062 | nijedan ispitani M ≤ 1296 |

- **Ocjena:** D36 sama (M = 36) čita točno 2-, 3- i 6-torziju. Za 4-torziju treba 8, a ne 4, u 2-adskom dijelu. Za punu 36-torziju treba 8·81. Sve je klasična CM teorija; novo je da je karta izvedena iz Abjad/D36 ideje i spojena s krivuljom iz snowflake ideje.

## 9. Uvjetni teorem: vortex greška ⇒ nema nula (2026-12-06, LEAN)

Neka je ψ(n; a) = Σ_{k ≤ n, k ≡ a (9)} Λ(k) za vortex klasu a ∈ (ℤ/9)ˣ = {1, 2, 4, 8, 7, 5}.

**Teorem (`VortexIdeas.vortex_GRH`).** Neka je 0 ≤ θ. Pretpostavimo da je ψ(n; a) − n/6 = O(n^θ) za svih šest vortex klasa. Tada nijedna od pet neglavnih Dirichletovih L-funkcija mod 9 nema nulu s Re s > θ. Za θ = 1/2 + ε to je GRH za tih pet karaktera.

Teorem je izgrađen u tri sloja:
- `VortexGRHCoreV1.zero_free_of_mul_eq_neg_deriv` (clean-rh): ako je L·F = −L′ na povezanom otvorenom skupu, a F je analitička, L nema nula. Dokaz ide preko reda nule (analyticOrderAt).
- `VortexGRHV1.zero_free_of_partial_sums` (clean-rh, generički u f): parcijalne sume O(n^θ) daju F(s) = s·∫ S(t) t^{−s−1} dt. Ta funkcija je analitička za Re s > θ i jednaka je LSeries f za Re s > 1. Ako je LSeries f = −G′/G, tada G nema nula za Re s > θ.
- `VortexGRHDirichletV1` (izvan clean-rh jer imenuje Λ): `dirichlet_zero_free` primjenjuje generički teorem na χ·Λ i Mathlibov L(χ). `char_sum_eq` je ortogonalnost: Σ χ(k)Λ(k) = Σ_a χ(a)(ψ(n; a) − n/6). Odatle slijedi `vortex_GRH`.

Provjera: `lean --trust=0` i `leanchecker` (exit 0). Aksiomi su samo [propext, Classical.choice, Quot.sound].

**Što ovo nije.**
- Nije dokaz RH ni GRH. Hipoteza (kvadratno-korijenska vortex greška) je ekvivalentna GRH mod 9; smjer „GRH ⇒ ograda” je klasičan i ovdje nije formaliziran.
- Glavni karakter, tj. ζ s polom u 1, nije pokriven.
- Smjer „ograda ⇒ nema nula” je klasičan (Landau). Ovdje je novo samo to što je izrečen u vortex klasama i strojno provjeren.

## 10. Rodinov dijagram je grupa karaktera mod 9, a utrka prostih ga čita (2026-12-06, NUMERIKA)

(ℤ/9)ˣ = ⟨2⟩ je ciklička grupa reda 6, a vortex ciklus 1→2→4→8→7→5 su potencije broja 2. Iz toga slijede dvije činjenice:
- Rodinova dva trokuta {1,4,7} i {2,5,8} su točno kvadrati i nekvadrati mod 9. To je kvadratni karakter, tj. ostatak mod 3.
- Rodinovi zrcalni parovi (a, 9−a), tj. {1,8}, {2,7}, {4,5}, su klase kubova {1,8}. To je kubni karakter χ₃ (χ₃(2) = ω).

**Utrka trokuta** (log-gustoća x u kojima {2,5,8} vodi): 0.928 do 10⁸, 0.937 do 10⁹. Ovo je klasična Čebiševljeva pristranost mod 3 (granica ≈ 0.999), samo izrečena u vortex jeziku.

**Utrka zrcalnih parova** upravljana je isključivo nulama jedne funkcije, L(s, χ₃ mod 9). Najniže nule su na t = −3.444, 5.320, −7.532, 7.835, …
- Model iz 66 nula (|t| < 60) prati normirane razlike E_k(x) = (log x/√x)(π(x; par k) − π/3) točku po točku, s korelacijom 0.93–0.96 za x ≥ 10⁵.
- Ostaje sustavni pomak, jer {1,8} zaostaje u prosjeku. Uzrok je vortex činjenica **p³ ≡ ±1 (mod 9) za svaki prosti p ≠ 3**: svi kubovi prostih padaju na os {1,8}. Zato π(x; {1,8}) gubi (1/3)·π(x^{1/3}) u odnosu na Π. U normiranim jedinicama to je pomak ≈ −(2/3)x^{−1/6}.
- Kad se taj član doda modelu, srednji pomak za x ≥ 10⁷ je −0.046 prema −0.055 u podacima (bez njega −0.011). Slaganje vođe raste s 0.82 na 0.84.

Udio log-mjere u kojoj {1,8} vodi raste: 0.118 (do 10⁸), 0.134 (10⁹), 0.150 (10¹⁰). Trokut {2,5,8} vodi 0.928 → 0.937 → 0.943.

**Zaključak.** Os {1,8} je usporena na svim dostupnim x. Pomak opada kao x^{−1/6}, pa je pod GRH+LI utrka asimptotski poštena (svaki par 1/3). Rubinstein–Sarnak vide samo članove reda √x, a ovaj je član reda x^{1/3}. Na dostupnim x on je usporediv sa šumom od nula. Ništa od ovoga nije novo kao teorija, ali je to provjerljiva veza tvoje 1–8 osi s nulama jedne L-funkcije.

Skripte: `scripts/race/{race.py, zeros_chi3.py, predict.py, pointwise.py, prime_powers.py}`.

**Lean (`VortexRodinV1.lean`).** Provjereno s `lean --trust=0` i leanchecker, samo standardni aksiomi:
- `vortex_cycle` i `vortex_eq_units`: vortex brojevi su točno jedinice mod 9, a ciklus su potencije broja 2.
- `triads_are_squares`: kvadrati vortex brojeva su točno {1,4,7}.
- `mirror_iff_sq`: a² = b² ⟺ b = ±a. **Zrcalni parovi su vlakna kvadriranja.**
- `triad_iff_cube`: a³ = b³ ⟺ a ≡ b (mod 3). **Trokuti su vlakna kubiranja.**
- `cubes_on_axis` i `prime_cube_on_axis`: za svaki prosti p ≠ 3 vrijedi p³ ≡ 1 ili 8 (mod 9). To je izvor zaostajanja osi {1,8}.

Dualnost: kvadriranje sažima zrcalni par u točku, a kubiranje sažima trokut u točku. (ℤ/9)ˣ ≅ C₂ × C₃, i Rodinova slika crta obje projekcije odjednom.

## 11. Codex korak 2: neovisna provjera (2026-12-06)

- Sekstični twistovi y² = x³ + D: tvrdnja „4p − a_p² ≡ 0 (mod 9) ⟺ 4D je kub mod p” vrijedi u svim slučajevima. Claude je provjerio brute-force brojanjem točaka 16 vrijednosti D i rascijepljene p < 1500 (p ∤ 6D): 1838 slučajeva, 0 nepodudaranja.
- DH kontrola Λ + εΛ_dual: 4 nule izvan pravca na |t| ≈ 137.465, simetrične oko ½ (0.369 + 0.631 = 1), kako funkcionalna jednadžba zahtijeva. Pravi twist ima 484/484 nule na pravcu. Bez Eulerovog produkta funkcionalna jednadžba ne drži nule na pravcu.

## 12. Uvjetni teorem za samu ζ (2026-12-06, LEAN)

**`VortexIdeas.zeta_zero_free_of_psi`.** Ako je ψ(n) − n = O(n^θ) uz 0 ≤ θ, tada ζ(s) ≠ 0 za svaki s s Re s > θ. Uz θ = ½ + ε (za svaki ε > 0) to je RH.

- Pol u s = 1 je zaobiđen: U = {Re s > θ} \ {1} je povezan kao unija četiri konveksna dijela (Re > 1, gornji i donji poluprostor, pruga θ < Re < 1). Na U su ζ i F(s) = s·𝓜S(−s) + ζ(s) analitičke, gdje je S parcijalna suma od Λ − 1. Za Re s > 1 vrijedi ζ·F = −ζ′, pa po teoremu identiteta vrijedi na cijelom U. Argument s redom nule (`VortexGRHCoreV1`) tada isključuje nule. Za Re s ≥ 1 koristi se Mathlibov `riemannZeta_ne_zero_of_one_le_re`.
- Provjera: `lean --trust=0` i leanchecker (exit 0), samo [propext, Classical.choice, Quot.sound].

**Što ovo nije.** Ovo nije dokaz RH. Hipoteza je ekvivalentna RH, a smjer „ograda ⇒ nema nula” je klasičan (Landau/von Koch). Ovdje je strojno provjeren i spojen s vortex modulima: §9 pokriva 5 neglavnih karaktera mod 9, §12 pokriva ζ.

## 13. Vortex hipoteza ⇒ RH + GRH mod 9 (2026-12-06, LEAN + NUMERIKA)

**V(θ):** za svih šest vortex klasa a ∈ {1,2,4,8,7,5} vrijedi ψ(n; a) − n/6 = O(n^θ).

**Teorem `vortex_hypothesis_zero_free`** (`VortexHypothesisV1.lean`; `lean --trust=0` i leanchecker exit 0, samo standardni aksiomi): ako je 0 < θ i vrijedi V(θ), onda ζ i svih pet neglavnih L(χ) mod 9 nemaju nula za Re s > θ. Za θ = ½ + ε to je RH zajedno s GRH mod 9, iz jedne vortex pretpostavke.

Sastavni dijelovi:
- `psi_decomp`: ψ(n) = Σ_{vortex a} ψ(n; a) + T(n). T(n) je masa u klasi „3-6-9”, tj. u višekratnicima od 3.
- `T3_le_log`: T(n) ≤ log n. Klasa 3-6-9 sadrži samo potencije broja 3: T(n) = ⌊log₃ n⌋·log 3.
- `vortex_hypothesis_psi`: V(θ) ⇒ ψ(n) − n = O(n^θ). Odatle §12 daje ζ, a §9 daje L(χ).

U tvom jeziku: os 3-6-9 ne nosi gotovo ništa (najviše log n), a cijela RH stoji na šest vortex klasa.

**Numerika** (`scripts/race/vortex_psi.py`, sve proste potencije, 500 log-točaka do 10¹⁰):

| X | max_a max_{x≤X} \|ψ(x;a) − x/6\| | efektivni θ | /(√X log²X) |
|---|---:|---:|---:|
| 10⁶ | 360.6 | 0.426 | 0.0019 |
| 10⁸ | 4197.7 | 0.453 | 0.0012 |
| 10¹⁰ | 45221.6 | 0.466 | 0.0009 |

Na [10³, 10¹⁰] je max |greška|/√x = 0.668 (kod x ≈ 2.19·10⁹). To je u skladu s V(½+ε). Konačni račun ne može dokazati asimptotsku tvrdnju.

**Što ovo nije.** Ovo nije dokaz RH. V(½+ε) je ekvivalentna RH + GRH mod 9 (obrat je klasičan i ovdje nije formaliziran). Dobivena je točna, strojno provjerena redukcija na tvoje vortex klase.

## 14. Zakon kubova vrijedi i izvan mod 9 (2026-12-06, NUMERIKA)

**Predviđanje, zapisano prije računa.** Neka je N₃(a) broj kubnih korijena od a mod q. Kubovi prostih ulaze u π(x; q, a) kao −(1/3)·π(x^{1/3}; kubovi ≡ a). U normiranim jedinicama E = (log x/√x)(φ(q)π(x;q,a) − π(x)) to daje pomak ≈ −(N₃(a) − 1)·x^{−1/6}. Rubinstein–Sarnak vide samo kvadrate, a ovo je sljedeći član. Utječe samo na module gdje kubiranje nije bijekcija (3 | φ(q)). Mod 9 je bio prvi slučaj (§10).

**Mod 7.** Kubovi jedinica su opet samo ±1 = {1, 6}, kao zrcalna os mod 9. Uspoređujem klase s istim brojem kvadratnih korijena, pa se kvadratni (RS) član poništava.
- Bez oduzimanja nula (`cube_law.py`, do 10¹⁰): predznak je točan u 7 od 8 usporedbi (mod 7 i mod 13), ali sve je unutar šuma (sem ≈ 0.5). Mod 11 nema efekta, jer je tamo kubiranje bijekcija.
- S oduzimanjem nula (`zeros_mod7.py`, 306 nula svih 5 L(χ mod 7) za |t| < 60; `cube_law7.py`): model prati podatke s korelacijom 0.95. Srednji rezidual:

| usporedba | prozor | bez kubnog člana | s kubnim članom |
|---|---|---:|---:|
| 6 − mean(3,5) | [10⁵,10⁷) | −0.556 | −0.174 |
| 6 − mean(3,5) | [10⁷,10¹⁰) | −0.179 | −0.032 |
| 1 − mean(2,4) | [10⁵,10⁷) | −0.478 | −0.167 |
| 1 − mean(2,4) | [10⁷,10¹⁰) | −0.156 | −0.022 |

Kubni član uklanja 70–85 % sustavnog pomaka. Ostatak na malim x je u skladu s odsijecanjem nula na |t| < 60.

**Zaključak.** Tvoje opažanje „os 1–8 zaostaje” nije osobina broja 9. To je opći treći član Čebiševljeve pristranosti: klase u kojima leže kubovi prostih zaostaju za ≈ (N₃ − 1)·x^{−1/6}. Na dostupnim x je usporediv sa šumom od nula, a asimptotski nestaje. Kao teorija je klasičan (razvoj π = Π − Σ π_m/m), ali eksplicitno izmjeren i potvrđen na dva modula.

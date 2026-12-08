# AEGIS Ω — Möbius Binary Resonance (MBR) — rezultati

**Ispravka statusa 2026-12-08 — koristiti postojeći VRDP dokaz prije novog rada.** Na pinu `f308f88c69f36c42e2aab4eb7c8cc79a04cd6c13`, `vrdp/VortexDilationV1.lean` (blob `5726d94b4969a01c495c8855086bcbdb60513ef2`) već sadrži `LSeries_dil` (164), `LSeries_defect` (178), `LSeries_b` (205), `factor_ne_zero` (211), `summable_b` (235), `strip_zero_free` (250), `halfplane_minus_one` (322), `zeta_zero_free_of_mode` (389) i `vrdp_obstruction` (457). `abjad_vortex/VortexGRHV1.lean` već sadrži `F_eq_LSeries` (59) za parcijalne sume s točkastom Big-O hipotezom. `vrdp/REZULTATI.md` §1 bilježi prethodni replay, a §2 već opisuje L²→Mellin→zero-free redukciju (papir; točkasta varijanta LEAN). Prethodne ChatGPT oznake da beskonačni Dirichletov identitet i analitički zero-free argument ne postoje su netačne. Novi MBR moduli pružaju specifičnu L²/Abel formalizaciju, ali ne novu aritmetičku uštedu; njihovi replay zapisi ostaju valjani. Ako je potreban spoj nove L² formulacije na stari VRDP, koristiti postojeće deklaracije i provjeriti tačne hipoteze, ne dokazivati ih ponovo. Bezuslovna rezidualna ograda RH-snage nije potvrđena ovim pregledom; ne označavati je dokazanom niti tvrditi RH. Nije izvršen novi kernel replay u ovoj ispravci.


Status: **LEAN (trust=0 + leanchecker exit 0) za egzaktne identitete i elementarnu ogradu malog sektora + NUMERIKA.**
Veliki sektor (d > X^{2/3}) je **otvoren**. RH **nije** dokazana. Nema `sorry`, nema novih aksioma; aksiomi = [propext, Classical.choice, Quot.sound].

Fajlovi: `VortexMobiusResonanceV1.lean` (516 linija), `scripts/mbr.py`, `scripts/mbr.log`.

## 1. Formalno dokazano (Lean, `VortexIdeas.MobiusResonanceV1`)

| Teorem | Sadržaj |
|---|---|
| `resonance` | Za d,e ≥ 1, uz r_d(n) = (−1)^⌊n/d⌋: Σ_{n<2·lcm(d,e)} r_d(n) r_e(n) = 2·gcd(d,e) ako v₂(d)=v₂(e), inače 0. Ekvivalentno: srednja vrijednost je gcd²/(de) ili 0. **Opći dokaz**, ne konačna provjera: svođenje r_{gd}(n)=r_d(⌊n/g⌋) na koprimni slučaj, r_d(m)=(−1)^m(−1)^{m mod d} za neparan d, faktorizacija CRT sume. |
| `psi_moebius` | ψ(n) = −Σ_{d≤n} μ(d) log d ⌊n/d⌋ |
| `B_moebius` | B(n) = ψ(n) − 2ψ(n/2) = −Σ_{d≤n} μ(d) log d · (⌊n/d⌋ mod 2) |
| `H_eq` | B(2n) − B(n) = ψ(2n) − 3ψ(n) + 2ψ(n/2) |
| `pair_bound` | \|Σ_{n<N} r_d r_e\| ≤ N·gcd²/(de) + 4de (rezonanca + greška prozora periodičnog signala) |
| `energy_le` | Σ_{n<N} (Σ_{d≤R} a_d r_d(n))² ≤ A²·(N·G(R) + 4(Σ_{d≤R} d)²) za \|a_d\| ≤ A |
| `gram_sum_le` | G(R) = Σ_{d,e≤R} gcd²/(de) ≤ R(1+log R)² (preko gcd²/(de) ≤ Σ_{k\|d,k\|e}(k/d)(k/e) i harmonijske ograde) |
| `small_sector` | **Σ_{n<N} (Σ_{d≤R} μ(d) log d · r_d(n))² ≤ log²R·(N·R(1+log R)² + 4(Σ_{d≤R} d)²)** |

Posljedica `small_sector` (bezuslovno, elementarno, formalno): za R ≤ N^{1/2} je energija malog sektora
≪ N·R·log⁴R + R⁴·log²R, naspram trivijalnih N·R²·log²R. Za R = N^{1/2} to daje **N^{3/2} log⁴N umjesto N² log²N**, dakle uštedu potencije N^{1/2}.

Faktor H: Dirichletov red od ψ(2x)−3ψ(x)+2ψ(x/2) je (−ζ′/ζ)(s)·(2^s − 3 + 2^{1−s}) = (−ζ′/ζ)(s)·(2^s−1)(1−2^{1−s}).
Nule faktora su samo na Re s = 0 i Re s = 1, pa H ne uvodi i ne skriva nule u otvorenoj traci (provjereno na papiru, nije u Leanu).

## 2. Zavisnost od velikog sita (NIJE u Mathlibu)

Mathlib (verzija u ovom okruženju) **nema** veliko sito ni dualnu nejednakost velikog sita. Zato:

- `small_sector` u Leanu koristi samo elementarnu grešku prozora 4(Σd)² ≈ R⁴, korisnu samo za **R < N^{1/2}**.
- Korisnikov argument za **R = X^{2/3}** provjeren je **samo na papiru**:
  frekvencije a/(2q) s q ≤ 2R imaju razmak ≥ 1/(4R²); dualno veliko sito daje (X + 4R²)·Σ|b_ν|²;
  Σ|b_ν|² je Gramov prosjek ≤ log²R·G(R) ≪ R log⁴R (s `gram_sum_le`).
  Ukupno O((X + R²)·R·log⁴R), za R = X^{2/3}: **O(X² log⁴X)**. To je korektno; konstanta −½Σ_{d≤R} μ(d) log d se poništava dilatacijom H.
  Napomena: točan eksponent logaritma ovisi o normalizaciji; s Gramovom ogradom iz Leana dobije se log⁴, ne log².
- **Evidentirana zavisnost:** veliki sektor za R = X^{2/3} = [veliko sito, nije formalizirano] + `gram_sum_le` + `resonance` (formalizirano).

## 3. Što ograda malog sektora (ne) koristi

Numerička kontrola zamjenjuje μ(d) slučajnim znakovima ±1 (isti nosač): E_rand/(X ln X)² se poklapa s μ-verzijom (0.0022 vs 0.0023 na 2^17).
Ograda malog sektora je dakle fenomen **ortogonalnosti r_d** (rezonanca + veliko sito) i **ne koristi aritmetiku od μ**.
Ona je pošten, bezuslovan rezultat, ali ne nosi informaciju o nulama ζ.

## 4. Otvoreni sektor d > X^{2/3}

- Grupiranjem po kvocijentu q = ⌊x/d⌋ (O(X^{1/3}) vrijednosti) veliki sektor postaje alternirajuća suma
  Σ_q ±[W(x/q) − W(x/(q+1))], W(y) = Σ_{d≤y} μ(d) log d. To su kratke Möbiusove sume duljine ~X^{1/3} na visini ~X^{2/3}.
- Model jedne nule: nula ρ = β+iγ s β > 1−δ dala bi doprinos energiji ≫ X^{2β+1}. Svaka ušteda potencije u ovom sektoru stoga **mora sadržavati novu informaciju o nulama** (traku bez nula).
  To je **zahtjev na metodu, ne dokaz nemogućnosti** nezavisne aritmetičke metode.
- Poznato bezuslovno: Vinogradov–Korobov (samo log-uštede za M(x)); Motohashi/Ramachandra kratki intervali h ≥ y^{7/12+ε} (log-uštede); Matomäki–Radziwiłł (gotovo svi kratki intervali, o(1)). Nijedno ne daje uštedu potencije ovdje.
- Bilinearne dekompozicije (Vaughan/Heath-Brown) i korelacije susjednih kvocijentnih intervala su sljedeći konkretni pokušaj; **nije pretpostavljena** kvadratno-korijenska ograda Mertensove funkcije.

## 5. Numerika (`scripts/mbr.log`)

- Rezonanca: 14400 parova d,e ≤ 120, 0 nepodudaranja. B-transformacija: ψ-oblik = Möbius-oblik na n = 1000, 77777, 524291.
- H na [X,2X), R = X^{2/3}, X = 2^10…2^17: E_H/X² ∈ [1.02, 1.65]; E_small/X² → 0.31; E_large/X² → 1.62;
  trivijalna ograda X R² ln²R / X² raste 212 → 3134. Veliki sektor nosi većinu energije.

## 6. Iskreni sažetak (stanje prije §7)

Novo i dokazano: opći zakon binarne rezonance i bezuslovna formalna ograda malog sektora s uštedom potencije za R ≤ N^{1/2}.
Nije dokazano: išta o nulama ζ. Veliki sektor je jedino mjesto gdje bi RH-informacija mogla ući, i on je otvoren.

## 7. Nastavak: veliki sektor (skripte u `scripts/large/`)

### 7.1 Prethodna literatura (obavezno navesti)
Identitet ⌊x/d⌋ mod 2 = 2{x/(2d)} − {x/d} (provjeren na 10⁵ slučajnih x, d) pokazuje da su r_d diskretna verzija
**Nyman–Beurling / Báez-Duarte** baze razlomljenih dijelova {x/d}. Zakon rezonance je diskretni analogon Gramovih
formula tog okvira (Vasyunin). Da RH-sadržaj leži u velikim d je poznati fenomen tog kriterija.
MBR zato **nije nezavisan novi pravac**; to je diskretni Nyman–Beurling s Möbiusovim koeficijentima μ(d) log d.
Identitet za ψ preko Σ μ(d) log d ⌊x/d⌋ je klasičan.

### 7.2 Novo: mali sektor do R = X^{2/3} bez velikog sita (verzija s log² je sada u Leanu, vidi §7.5)
Za d < e neka je dev(d,e) = sup_M |Σ_{n<M} r_d r_e − M·m(d,e)|.
- Najgori pojedinačni slučaj je dev ≈ d²/4 (susjedni e = d+1, „udari“ bliskih frekvencija). Zato elementarni prozor iz §1 staje kod N^{1/2}.
- Ali zbroj se ponaša kao **Σ_{d<e≤R} dev(d,e) ≈ 0.090·R³ ln R**, stabilno za R = 10…160 (`pairsum.log`).
- Skica dokaza:
  1. sumacija po dijelovima po blokovima duljine e: S_de(M) = −2Σ_{t<M/e}(−1)^t σ_d(te) + O(d), gdje je σ_d trokutasti val.
  2. σ(x+d) = d − σ(x) uklanja (−1)^t, pa se dobije Σ_t σ_d(t(d+e) mod 2d).
  3. Fourierovi koeficijenti trokutastog vala su ≪ d/j², a geometrijske sume ≤ 1/(2‖θ‖).
  4. Zbrajanje po e daje Σ_{e≤R} dev(d,e) ≪ d·R·log R·loglog R, pa Σ_{d,e} ≪ R³ log R loglog R.
- Posljedica: Σ_{n<N}(Σ_{d≤R} a_d r_d(n))² ≤ A²(N·R(1+log R)² + C·R³ log R loglog R) za sve N, R,
  pa je **E_small ≪ X² log³X loglog X za R = X^{2/3}** bez velikog sita (bolji log od papirnog log⁴).
- Status: koraci 1–3 su formalizirani (§7.5), s nešto slabijim logaritmom: Σ_{e≤R} dev ≪ d·R·log²R umjesto d·R·log R·loglog R.
  Ovo je, kao i §3, fenomen ortogonalnosti; ne nosi informaciju o nulama.
- Granica R³ ≍ X² je prirodna: broj frekvencija × razmak; iznad X^{2/3} nijedna metoda drugog momenta ovog tipa ne pomaže.

### 7.3 Struktura velikog sektora (numerika, `large3.log`, verificirano: max|H − Σ dijelova| = 5·10⁻¹¹)
E_large/X² ≈ 1.7–2.2 za X = 2^12…2^16. Po d-rasponima:

| X | (R, X^0.8] | (X^0.8, X/2] | (X/2, 4X) | Σ energija dijelova / E | slučajni znakovi: E/X² |
|---|---|---|---|---|---|
| 2^12 | 2.08 | 6.50 | 13.65 | 11.2 | 157 |
| 2^14 | 1.82 | 13.54 | 24.66 | 18.7 | 48 |
| 2^16 | 1.67 | 18.18 | 27.19 | 28.2 | 147 |

- S μ se dijelovi **jako poništavaju** (zbroj energija dijelova je 11–28× ukupna). Sa slučajnim znakovima su nekorelirani (omjer ≈ 1), a ukupno je ≈ X² log²X.
  To je stvarna aritmetika μ, i ona djeluje **između** d-raspona, ne unutar njih.
- Svaki dio zasebno ima energiju ≍ X²: rezanje velikog sektora na rasponima ne gubi potenciju, ali ni ne pomaže.
- **Ključni strukturni razlog zašto MBR ovdje ne daje ništa:** za d > X^{1−ε} je ⌊n/d⌋ < X^ε na [X, 2X), pa r_d ima O(X^ε) promjena znaka.
  Oscilacija koja je pokretala mali sektor nestaje. Gornji dio (d > X/2) je fiksna kombinacija dugih suma W(y) = Σ_{d≤y} μ(d) log d
  na visinama ≍ X: −W(2n) + 2W(n) − W(n/2) (+ članovi s ⌊·⌋ ≤ 7). Njegov Dirichletov red je −(1/ζ)′(s)·(2^{s/2} − 2^{−s/2})², bez nula faktora u otvorenoj traci.
  Ograda njegove srednje kvadratne vrijednosti s uštedom potencije je po Plancherelu ista snaga kao pruga bez nula.
- Kvocijentno grupiranje (q = ⌊x/d⌋) nije pouzdano po komponentama: rubni članovi W(R) ulaze u pojedine q i poništavaju se tek u zbroju, pa „dijagonala“ izgleda 30–95× veća od ukupnog.
  Prosječna korelacija susjednih neparnih kvocijenata je ≈ 0 (od −0.17 do +0.15). Poništavanje nije lokalno među susjednim kvocijentima.
- Ispravka greške u vlastitoj analizi: W(y) **nema** glavnog člana −y, jer je Σ μ(d) log d·d^{−s} = −(1/ζ)′(s) analitička u s = 1. Pa je W(y) = o(y).

### 7.4 Zaključak
- Dokazano: mali sektor je bezuslovan do X^{2/3}. Lean daje X² log⁴X bez velikog sita (§7.5). Bolji log³·loglog je za sada samo na papiru, uz numeriku.
- Lokalizacija: bezuslovno je ∫|H|² ≪ X^{2+ε} ⟺ E_large ≪ X^{2+ε}. Cijeli RH-sadržaj je u d > X^{2/3}, a unutar toga već u dugim sumama W na visini ≍ X.
- Za taj dio MBR mehanizam (binarna oscilacija) **strukturno nema oscilacije koju bi iskoristio**. Potrebna je nova informacija o nulama.
  Ovo je ograničenje **ove metode**, ne dokaz nemogućnosti aritmetičkog pristupa.
- RH nije dokazana.

### 7.5 Lean: korak 3 formaliziran (`MbrStep3Sig.lean`, `MbrFourier.lean`, `MbrStep3.lean`)
Provjera: `lean --trust=0` i `leanchecker` (exit 0) za sva tri modula. `#print axioms` daje samo [propext, Classical.choice, Quot.sound]. Nema `sorry`, novih aksioma ni Weilove forme.
- `MbrStep3Sig`: trokutasti val σ_d (0 ≤ σ ≤ d, σ(x+d) = d − σ(x)) i blok-dekompozicija.
  `S_approx`: |S_de(Te+ρ) + 2Σ_{t<T} h(t(d+e))| ≤ 3d, gdje je h = σ − d/2.
- `MbrFourier`: konačna Fourierova analiza na ℤ/P s ω = exp(2πi/P). Sadrži:
  - inverziju i tetivnu ogradu ‖ω^k − 1‖ ≥ 4·min(k, P−k)/P;
  - ogradu koeficijenta ‖ĥ_j‖ ≤ 1/‖ω^j − 1‖ za funkcije s korakom ≤ 1;
  - zbroj po korijenima Σ_y F(ω_Q^y) ≤ Q(1 + log Q) i prijenos na bilo koji primitivni korijen;
  - periodički prozor.
- `MbrStep3`: tri glavna rezultata.
  - `pair_bound_fourier`: |S_de(M) − M·S_de(L)/L| ≤ 11d + 6·B_d(d+e) za L = 2·lcm(d,e) i sve M.
  - `total_err_le`: Σ_{d,e≤R}(11d + 6B) ≤ 29R³(1 + log 2R)².
  - `energy_fourier` i `small_sector_fourier`:
    Σ_{n<N}(Σ_{d≤R} μ(d) log d · r_d(n))² ≤ log²R·(N·R(1+log R)² + 29R³(1+log 2R)²), za sve N, R.
- Posljedica za R = X^{2/3}, N ≍ X: E_small ≪ X² log⁴X **bezuslovno i formalno, bez velikog sita**. Ovo uklanja zavisnost iz §2 za mali sektor.
- Granica: ovo je ortogonalnost (ograda vrijedi za sve |a_d| ≤ A, pa ne koristi aritmetiku μ). Ne govori ništa o d > X^{2/3}. RH nije dokazana.

## 8. Vaughan u srednjem sektoru d ∈ (X^{2/3}, X^{0.9}] (skripte u `scripts/vaughan/`, NUMERIKA + PAPIR)
Vaughanov identitet za μ s F = μ·1_{≤U}:
- μ = 2F − F*F*1 + (1 − F*1)*(μ − F). Identitet je egzaktan.
- Za d > U ostaju dva dijela: Type I(d) = −(F*F*1)(d) i Type II(d) = ((1 − F*1)*(μ − F))(d).

### 8.1 Energija sektora (`v1.log`, X = 2^12…2^22, U = X^{1/3}, oštri rez)
- E_μ/X² ≈ 12–24, bez vidljivog rasta. Type I ≈ 5–10, Type II ≈ 18–31, slučajni znakovi ≈ 8–22.
- Pojedinačno je svaki dio ≍ X². To je tačno prag RH: E_total ≪ X^{2+ε} ⟺ RH.

### 8.2 Gramov glavni član ne vrijedi za d > √X (`v2.log`)
- Glavni član X·Σ a_d a_e·gcd²/(de)·[v₂(d) = v₂(e)] promašuje Type I za faktor 2–4, i to sve više kako X raste.
- Razlog: lcm(d,e) ≫ X, pa prozor [X, 2X) ne vidi punu periodu. Ortogonalnost iz §1–§7 ovdje nije pravi alat.

### 8.3 Eksplicitna formula za Type I (dokaz na papiru, provjereno u `v3.log`)
Uz m_U := Σ_{a≤U} μ(a)/a i Ψ_I(n) := ∫_lo^hi log s · (−1)^{⌊n/s⌋} ds vrijedi:

  Type I_U(n) = −m_U² · Ψ_I(n) + O(U² · (X/lo + log X) · log X).

Skica dokaza:
1. Type I(n) = −Σ_{m≤U²} (F*F)(m) · Σ_l log(ml) · (−1)^{⌊⌊n/m⌋/l⌋}.
2. Unutrašnju sumu podijeliti na blokove k = ⌊y/l⌋. Ima ih ≤ X/lo + 2, a Euler–Maclaurin daje grešku ≤ 2 log X po bloku.
3. Zamjena ⌊n/m⌋ → n/m mijenja integral za O(log² X).
4. Supstitucija s = ml daje (1/m)·Ψ_I(n). Zbroj po m daje Σ_m (F*F)(m)/m = m_U² egzaktno, jer je supp(F*F) ⊂ [1, U²]. Pritom je Σ|F*F| ≤ U².

Numerika (X = 2^14…2^20, U = 4…32): ostatak ≈ 1.3·U·X/lo, dakle bolje od dokazive ograde U²·X/lo. Za U = 4 je Type I ≈ −m_U²·Ψ s ostatkom od 5 %.
Posljedica: aritmetički sadržaj Type I dijela je **jedan broj m_U** pomnožen eksplicitnim jezgrom. Ψ_I je rubni član oštrog reza na hi, veličine ≈ hi²/X.

### 8.4 Glatka težina ubija rubni član, pa je Type I zanemariv (`v4.log`)
- Uz C^∞ težinu w(d) na log-skali s rampama na oba kraja: max_n |Type I_w(n)| ≤ 2.7·U·X/lo za sve testirane X i U.
- E(Type I_w)/X² pada: za U = 4 je 0.21 → 0.19 → 0.10 → 0.09, za U = 16 je 3.0 → 1.6 → 0.75 → 0.35 (X = 2^14 → 2^20). To odgovara U²·X^{−1/3}.
- Na papiru: uz Booleovu (alternirajuću) Euler–Maclaurinovu sumaciju i kompaktni nosač težine w, rubni članovi nestaju i Ψ_w ≪_J hi·(X/hi)^{−J}.
  Zajedno s §8.3, za U ≤ X^{1/12} slijedi **E(Type I_w) ≪ U⁴·X^{5/3}·log⁴X = o(X²)**, bezuslovno.
- Iskreno: ovo ne koristi aritmetiku μ. Dovoljna je struktura F*F*1 (duga glatka varijabla l) i |m_U| ≤ 1. To je klasična mudrost „Type I je lagan“, potvrđena u MBR okviru.

### 8.5 Zaključak i sljedeći korak
- Glatko otežan srednji sektor: E_μ,w = E(Type II_w) + O(X^{2−δ}). Unakrsni član se ograniči Cauchy–Schwarzom.
  Sav eventualni RH-sadržaj srednjeg sektora je u **bilinearnoj formi** Σ_{m,l>U} α_m β_l w(ml) log(ml) r_l(⌊n/m⌋), gdje su α = 1 − F*1 i β = μ na (U, ∞).
- Sljedeće: Type II preko r_l(y) = 2ψ(y/l) − 4ψ(y/2l) (egzaktno), Fourierovog razvoja ψ i bilinearnog velikog sita.
  Realno očekivanje: ušteda ≫ X² dolazi samo uz aritmetiku β = μ, pa je za X^{2+ε} potrebna informacija o nulama. Cilj je izmjeriti gdje tačno metoda staje.
- Status: §8.3 i §8.4 su papir + numerika, NISU u Leanu. RH nije dokazana.

### 8.6 Type II: da li je aritmetika μ bitna? (`v5.log`, `v6.log`, U = 16, glatka težina)
Type II_w = ((δ − F*1) * (μ − F)) · log · w. Kontrola zamjenjuje β = μ na (U, ∞) slučajnim znakovima na istom nosaču (5 seedova):

| X | β = μ | slučajni β: prosjek [min, max] |
|---|---|---|
| 2^14 | 21.1 | 10.1 [6.6, 15.1] |
| 2^16 | 12.8 | 13.1 [9.4, 17.6] |
| 2^18 | 14.4 | 19.3 [14.9, 24.6] |
| 2^20 | 10.0 | 19.5 [13.7, 25.0] |
| 2^22 | 15.7 | 25.1 [16.4, 32.9] |

(sve vrijednosti su E/X²)

- S μ nema trenda. Sa slučajnim β prosjek raste ×2.5 na rasponu X ×256. Rast je umjeren (log² ili mala potencija), pa ovo još **nije** dokaz potencijskog rasta.
- Ako se rast potvrdi na većim X, slijedi opstrukcija: nijedna bilinearna nejednakost koja koristi samo ograničenost koeficijenata ne može dati X^{2+ε}. Bezuslovna bilinearna ograda bi tada morala koristiti aritmetiku β = μ i strukturu α, a to vodi natrag na informaciju o nulama.
- **Ispravka:** |α| ≤ 1 općenito NE vrijedi za α = δ₁ − F*1. Primjer: U = 5 daje α(30) = −(μ(1) + μ(2) + μ(3) + μ(5)) = 2. Tačno je |α(m)| ≤ τ(m).
- Seedovi su samo uzorak. Egzaktno očekivanje E_β[E] = tr(G) je u §8.7. Logaritamski rast sam po sebi ne pobija granicu X^{2+ε}.
- Status: NUMERIKA, preliminarno. Za odluku treba X ≥ 2^26 ili egzaktno očekivanje E[slučajni β] na papiru.

### 8.7 Egzaktno slučajno očekivanje (`v7.log`)
Uz Rademacherove znakove β_l = ε_l|μ(l)| na l > U vrijedi egzaktno E_ε[E(T)] = tr(G) = Σ_l Σ_n A_l(n)², gdje je A_l(n) = Σ_m α_m c(ml) r_{ml}(n).

- tr(G)/X² = 10.09, 14.34, 18.10, 20.84 za X = 2^14, 2^16, 2^18, 2^20.
- To se slaže s prosjecima 5 seedova iz §8.6.
- Rast usporava (×1.42, ×1.26, ×1.15 po faktoru 4 u X), pa je logaritamskog tipa.
- **Zaključak:** ni slučajni znakovi ne daju potencijski rast iznad X². Preliminarna opstrukcija iz §8.6 se **povlači**: razlika između μ i slučajnih znakova je na log-skali i ne pobija granicu X^{2+ε}.

### 8.8 Deterministička opstrukcija za proizvoljne ograničene koeficijente (`MbrObstruction.lean`, LEAN)
Prijedlog konstrukcije došao je od ChatGPT-a; formalizacija je ovdje, u cjelobrojnom obliku.
- **`quot_const`:** iz m, l ∈ [A, A+K], n ∈ [B, B+H), k(A+K)² ≤ B i B+H ≤ (k+1)A² slijedi ⌊n/(ml)⌋ = k.
- **`coherent_energy`:** pod istim uslovima vrijedi Σ_{n∈[B,B+H)} (Σ_{m,l} c(ml) r_{ml}(n))² = H·(Σ_{m,l} c(ml))² za svaku težinu c. To je jednakost: na tom prozoru nema nikakvog poništavanja.
- **`obstruction`:** familija A = 8(k+1)t, K = t, B = k(A+K)², H = t²(48k² + 111k + 64).
  - Prozor je egzaktan: B + H = 64(k+1)³t².
  - Uz c ≥ c₀ ≥ 0 energija je ≥ H·(t+1)⁴·c₀².
  - Uz t ≍ N^{5/16}, k ≍ N^{1/8} i c = log·w dobija se energija ≫ N^{17/8}·log²N, gdje je N visina prozora.
- Provjera: `lean --trust=0` i `leanchecker` exit 0. Aksiomi su samo [propext, Classical.choice, Quot.sound]. Nema `sorry`.
- **Doseg:** ovo pobija univerzalnu ogradu X^{2+ε} za **proizvoljne ograničene** α, β (ovdje α = β = 1 na intervalu). Za stvarne α = δ₁ − F*1 i β = μ ne govori ništa.

### 8.9 Zašto μ razbija koherentne pravougaonike: identitet ljuski (`v8.log`)
**Egzaktno:** T(n) = Σ_d a_d r_d(n) = Σ_k (−1)^k s_k(n), gdje je s_k(n) = Σ_{n/(k+1) < d ≤ n/k} a_d.
- Pravougaonik iz §8.8 je podskup **jedne** hiperbolične ljuske ml ∈ (n/(k+1), n/k].
- Na ljusci T ne vidi pojedine (m, l), nego samo zbir koeficijenata konvolucije a_d = (α*β)(d)·c(d) na kratkom intervalu dužine n/k² na visini n/k.
- Za proizvoljne ograničene α, β taj zbir može biti maksimalan, tj. svi članovi istog znaka. Za β = μ on je zbir (μ − Type I)·c na kratkom intervalu. Koherentnost se tako razbija tačno onoliko koliko μ poništava na kratkim intervalima, a to je posljedica multiplikativnosti μ.

Numerika za stvarne Type II koeficijente (U = 16, X = 2^18…2^22, 2000 tačaka n, ljuske k ≍ X^κ):

| κ | ljuska (d ≍ X^{1−κ}) | θ = rms\|s_k\| / Σ_shell\|a_d\| | rms\|s_k\| / slučajna veličina | heuristički potreban θ ≤ X^{−(1−3κ)/2} |
|---|---|---|---|---|
| 0.05 | gornji sektor | 0.006 | 1.6 → 3.4 (raste) | 0.005 → 0.0015, **ne zadovoljava** |
| 0.10–0.30 | srednji sektor | 0.006–0.10 | 0.67–1.15 | 0.005–0.54, zadovoljava s faktorom 2–9 |

- U srednjem sektoru su zbirovi μ po ljuskama na nivou **slučajnog kvadratnog korijena**. To je ponašanje kakvo predviđa RH.
- U gornjem sektoru (d ≍ X) zbirovi su iznad slučajne veličine. Uzrok je glatki Type I/Mertensov dio (m_U²·dužina). To se poklapa s §7.3.

**Heuristički zahtjev (PAPIR).** Pretpostavka je da su znakovi kroz k nekorelirani, pa je |T| ≈ √K·ℓ·θ.
- Ljuske k ≍ X^κ daju energiju ≈ X^{3−3κ}·θ². Uslov ≤ X^{2+ε} traži θ ≤ X^{−(1−3κ)/2}.
- To je **tačno** veličina kvadratnog korijena koju RH daje za μ na intervalu dužine X^{1−2κ} na visini X^{1−κ}.
- Za κ ≥ 1/3 radi i trivijalno θ = 1. To ponovo daje prag X^{2/3} malog sektora, nezavisno od Leana.
- Za 0 < κ < 1/3 treba potencijska ušteda za μ na kratkim intervalima. Bezuslovno je poznato samo o(1) ili log-ušteda (Huxley, Motohashi–Ramachandra za dužine ≥ x^{7/12+ε}; Matomäki–Radziwiłł za skoro sve intervale). Ovo navodim iz literature i ovdje nisam ponovo provjeravao.
- **Zaključak:** bezuslovna bilinearna nejednakost za srednji sektor na nivou X^{2+ε} je ekvivalentna potencijskoj uštedi za μ na kratkim intervalima. Za κ → 0 to je snaga RH, a za κ ∈ (0, 1/3) snaga trake bez nula, čija širina zavisi od κ. Metoda staje tačno tu. RH nije dokazana.

### 8.10 Anomalija na κ = 0.05 je glavni član, ne μ (`v9.log`)
**Egzaktno:** α*β = (δ₁ − F*1)*(μ − F) = μ − 2F + F*F*1, jer je 1*μ = δ₁. Identitet je provjeren numerički (`assert`).
- F*F*1 ima srednju gustoću m_U² (m_U = Σ_{a≤U} μ(a)/a = +0.0607 za U = 16).
- Zato je s_k = m_U²·Σ_shell log d + (μ-dio) + ((F*F*1 − m_U²)-dio).

Vrijednosti su rms po ljuskama podijeljen sa slučajnom veličinom √(Σ a_d²):

| X | κ | ukupno | glavni član m_U² log | μ·log | F*F*1 − m_U² |
|---|---|---|---|---|---|
| 2^18 | 0.05 | 1.56 | 1.48 | 0.31 | 0.008 |
| 2^20 | 0.05 | 1.69 | 1.70 | 0.22 | 0.005 |
| 2^22 | 0.05 | 3.38 | 3.40 | 0.22 | 0.003 |
| 2^22 | 0.10 | 1.95 | 1.86 | 0.51 | 0.006 |
| 2^22 | 0.20 | 0.90 | 0.39 | 0.79 | 0.027 |

- Višak iznad slučajne veličine dolazi **u potpunosti** od glatkog glavnog člana m_U²·log d. To je deterministički niz, a ne aritmetički znak.
- Ostatak (F*F*1 − m_U²) je zanemariv.
- Sam μ je na svim skalama **ispod** slučajne veličine (0.22–0.79). Nigdje ne pokazuje koherenciju.
- **Posljedica (NUMERIKA + egzaktni identitet):** Type II = glatki dio m_U²·log + μ·log + ostatak. Glatki dio pripada istoj klasi kao Type I iz §8.3, gdje glatke težine ubijaju rubni član. Pravi aritmetički sadržaj je samo μ·log, a on se u ljuskama ponaša kao kvadratni korijen.
- **Otvoreno:** treba dokazati da se energija glatkog dijela m_U²·Σ_d log d·w(d) r_d(n) za d do X kontroliše bez gubitka. §8.3 to pokriva samo do U. Glavni problem i dalje ostaje kratki zbir μ iz §8.9. RH nije dokazana.

### 8.11 Glatki dio: Type I i Type II ga nose sa suprotnim znakom (`v10.log`)
**Egzaktno:** Type I = −F*F*1 i Type II = μ − 2F + F*F*1, pa je Type I + Type II = μ − 2F.
- Glatka sredina m_U² od F*F*1 ulazi u Type I s −1, a u Type II s +1.
- Pomak S = m_U² je zato samo prerasporedba unutar Vaughanove podjele.
- Energije E/X² s težinom log·bump na sektoru (lo, hi]:

| X | sektor | I | II | S | II − S | I + S | I + II |
|---|---|---|---|---|---|---|---|
| 2^16 | srednji (X^{2/3}, X^{0.9}] | 1.64 | 12.76 | 0.002 | 12.73 | 1.64 | 11.58 |
| 2^20 | srednji | 0.35 | 10.04 | 0.001 | 10.05 | 0.35 | 9.65 |
| 2^14 | gornji (X^{0.9}, 2X] | 4.01 | 30.6 | 3.71 | 32.4 | 0.315 | 32.2 |
| 2^16 | gornji | 19.0 | 31.3 | 18.9 | 30.2 | 0.109 | 30.1 |
| 2^18 | gornji | 90.9 | 104.0 | 90.8 | 32.6 | 0.038 | 32.6 |

- **Srednji sektor:** glatki dio je zanemariv (S ≈ 0.001·X²). Glatka težina ga ubija, kao u §8.3.
- **Gornji sektor:** S, a s njim i Type I i Type II **odvojeno**, raste ×4.8 po faktoru 4 u X, dakle potencijski iznad X² (otprilike X³ log).
  - Odvojene ocjene za Type I i Type II tu zato **ne mogu** dati X^{2+ε}. To je artefakt same podjele, a ne aritmetike.
- **Recentriranje:**
  - I' = I + S = −(F*F*1 − m_U²) ima energiju koja **opada** (0.32 → 0.11 → 0.04).
  - II' = II − S je stabilan, ≈ I + II ≈ 32·X².
  - Ispravna podjela je dakle I', koji je čisto glatki ili periodični dio, plus II', koji je čista aritmetika μ.
- **Egzaktna struktura I' (dokazivo, kandidat za LEAN):** F*F*1(d) = Σ_{a,b≤U, ab|d} μ(a)μ(b) je **periodičan** s periodom P = lcm{ab : a, b ≤ U}, sa sredinom tačno Σ μ(a)μ(b)/(ab) = m_U².
  - I' je dakle periodični niz sredine nula, pomnožen glatkom težinom.
  - Njegova MBR energija se može egzaktno razviti po rezidualima mod P, bez ikakvog znanja o μ izvan [1, U].
- **Otvoreno:** dokaz da je E(I') = o(X²), odnosno ograničenje za periodične koeficijente sredine nula. Aritmetička prepreka ostaje samo II' (kratki zbirovi μ, §8.9). RH nije dokazana.

### 8.12 Recentrirani Type I dio I' je o(X²) za d ≥ X^{1/2+ε}U² (`MbrPeriodic.lean` LEAN + papir, `v11.log`)
**(1) LEAN: `multiples_sum_dev` i `ff1_partial_dev`.**
- Za konačnu kombinaciju indikatora višekratnika Σ_i c_i [m_i ∣ d] parcijalne sume na (0, N] odstupaju od N·Σ c_i/m_i najviše za Σ|c_i|.
- Instanca za F*F*1: |Σ_{d≤N} F*F*1(d) − N·m_U²| ≤ U².
- Provjera: `lean --trust=0` i `leanchecker` završavaju s exit 0. Aksiomi su samo [propext, Classical.choice, Quot.sound]. Nema `sorry`.

**(2) PAPIR: korak koji još nije u Leanu.**
- Uzmimo identitet ljuski (§8.9) i Abelovu sumaciju na svakoj ljusci, s težinom g = log·w.
- Na svakoj ljusci vrijedi |Σ q(d)g(d)| ≤ U²·(sup g + Var_ljuska g).
- Broj ljuski koje sijeku (lo, hi] je ≤ n/lo + 2.
- Odatle |T_{I'}(n)| ≤ U²((2X/lo + 2)·sup g + Var g), pa je **E(I') ≪ U⁴ X³ log²X / lo²**.
- To je o(X²) čim je lo ≥ X^{1/2+ε}·U².
- Za srednji sektor (lo = X^{2/3}) to daje U⁴X^{5/3}log²X, u skladu sa §8.3. Gornji sektor je pokriven u potpunosti.

**(3) NUMERIKA (`v11.log`).**
- max|Q| je 8.5–12.1, što je ≤ Q_U = 121 ≤ U² = 256.
- Stvarna E(I') je za faktor 10⁻⁵ ispod ocjene, a ocjena/X² opada (gornji sektor 7844 → 2970 → 1103).

**Status:** glatki ili periodični dio Vaughanove podjele je zatvoren za d ≥ X^{1/2+ε}U², uz Lean za ključnu lemu i papir za Abelov korak. Ispod √X radi mali sektor (§7), a on je formalizovan do X^{2/3}. Kao aritmetička prepreka ostaje samo II' = μ·log, odnosno kratki zbirovi μ (§8.9). **RH nije dokazana.**

**Dopuna (LEAN `abel_bound`):** Abelov korak je formalizovan općenito: ako je |Σ_{i<k} q_i| ≤ Q za sve k ≤ n, onda je |Σ_{i<n} f_i q_i| ≤ Q·(|f_{n−1}| + Σ|f_{i+1} − f_i|). Provjeren je s trust=0 i leanchecker, uz iste aksiome.
- **Još na papiru:** spoj tri koraka, tj. pomak intervala ljuske na range, prebrojavanje ljuski ≤ n/lo + 2 i sabiranje energije.
- **Sljedeće:** formalizovati taj spoj i dobiti punu Lean ocjenu E(I') ≤ C·U⁴X³log²X/lo².


**Dopuna 2026-12-07 (LEAN, nezavisni replay):** `MbrPeriodicShells.lean` formalizuje dosad papirni spoj iz §8.12: `ff1_shifted_partial_dev` (2U²), `ff1_shell_abel`, `centeredWave_shell_identity`, `shell_variations_le`, `shellCount_window_le` i `recentredTypeI_energy_bound`. Za X≥2, 0<lo≤2X, hi≤2X, sup|w|≤1 i diskretnu TV(w)≤2, `recentredTypeI_energy_bump` daje eksplicitno E(I') ≤ 2304 U⁴X³log²X/lo². `lean --trust=0` i `leanchecker` završili exit 0; svih 15 ispisanih teorema ima samo propext, Classical.choice, Quot.sound. Vidi `MBR812_REPLAY.md`. Ovo formalizuje konačnu ogradu, ne još asimptotski limit ni uslove konkretne bump implementacije. Jača U² ograda iz §8.14 ostaje zaseban sljedeći korak. Type II, G_X i RH ostaju otvoreni.

**Dopuna — oštrija ograda (LEAN, 2026-12-07):** `MbrPeriodicSharp.lean` dokazuje `shifted_div_floor_gap`, `multiples_shifted_sum_dev`, `ff1_shifted_partial_dev_sharp` i `recentredTypeI_energy_bump_sharp`. Time je papirna ispravka iz §8.14 formalizovana: pomjerena ograda je U², a energetska konstanta 576 umjesto 2304, pod istim eksplicitnim uslovima. Oba replaya izlaz 0; 10 ispisa standardnih aksioma. Izvorni modul i njegove granice nisu izmijenjeni. Asimptotski limit i konkretna bump težina još zahtijevaju formalizaciju. Vidi `MBR812_REPLAY.md`.

**Dopuna — formalni little-o i unimodalne težine (LEAN, 2026-12-07):** `MbrPeriodicAsymptotic.lean` prenosi oštru ogradu 576 na normalizovanu energiju i dokazuje E(I') = o(X²) uz fiksni ε>0, lo(X)≥X^(1/2+ε)U(X)² i eventualne ranije uslove, za promjenljive U,lo,hi,w. `MbrPeriodicWeight.lean` dokazuje TV(w)=2w(m)−w(lo+1)−w(hi) za unimodalnu težinu s vrhom m∈(lo,hi], pa iz 0≤w≤1 slijedi TV≤2 i ista konačna ograda bez zasebne TV hipoteze. Oba modula: trust=0 i leanchecker exit 0, ukupno 10 ispisa standardnih aksioma. Konkretna Python bump težina još nije formalno provjerena. Type II, G_X i RH ostaju otvoreni. Vidi `MBR812_REPLAY.md`.

**Završni spoj (LEAN, 2026-12-07):** `MbrPeriodicUnimodalLimit.lean`, `recentredTypeI_energy_isLittleO_unimodal`, izvodi E(I')=o(X²) direktno iz eventualnih sektorskih uslova, fiksnog ε>0, praga lo≥X^(1/2+ε)U² i unimodalnosti 0≤w≤1 za promjenljive familije; TV≤2 nije dodatna pretpostavka. Lean trust=0 i leanchecker exit 0, samo standardni aksiomi. Ovo ne verificira konkretnu floating-point bump implementaciju niti zatvara Type II, G_X ili RH.

### 8.13 Zatvaranje kruga: μ·log energija je egzaktno PNT greška (`MbrChebyshev.lean` LEAN, `v12.log`)
**(1) LEAN `mbr_mu_log_chebyshev`.** Za n ≤ N vrijedi

  Σ_{d≤N} μ(d)·log d·(−1)^{⌊n/d⌋} = C_N + 2ψ(n) − 4ψ(⌊n/2⌋),   gdje je C_N = Σ_{d≤N} μ(d) log d.

- Sastojci:
  - `floor_sum`: Σ_d f(d)⌊n/d⌋ = Σ_{m≤n} Σ_{d|m} f(d);
  - `mu_log_floor`: Σ_d μ(d)·log d·⌊n/d⌋ = −ψ(n), preko Mathlibovog `sum_moebius_mul_log_eq`;
  - `r_floor`: (−1)^{⌊n/d⌋} = 1 − 2⌊n/d⌋ + 4⌊⌊n/2⌋/d⌋.
- Provjera: `lean --trust=0` i `leanchecker` završavaju s exit 0. Aksiomi su samo [propext, Classical.choice, Quot.sound]. Nema `sorry`.
- Numerički je identitet tačan do 10⁻¹¹ za svako n ≤ 3000.

**(2) Posljedica: točna redukcija.** Uz N = 2X i Δ = ψ − id linearni dijelovi se poništavaju (2n − 4⌊n/2⌋ ∈ {0, 2}), pa je

  E_full(μ·log) = Σ_{n∈[X,2X)} (C_N + 2Δ(n) − 4Δ(⌊n/2⌋) + O(1))².

- E_full ≪ X^{2+ε} zahtijeva C_{2X} ≪ X^{1/2+ε} **i** srednji kvadrat od Δ(n) − 2Δ(n/2) ≪ X^{1+ε}. Oba uslova su RH-snage.
- Obrat preko Ω-rezultata za Δ (nula β + iγ s β > 1/2 daje faktor (1 − 2^{1−ρ}) ≠ 0) je PAPIR i literatura. Ovdje nije formalizovan.
- Bezuslovno (de la Vallée Poussin) dobija se samo E_full ≪ X³·exp(−c√log X).

**(3) Vaughan je kružan (egzaktno, iz §8.11).** II' = (μ − 2F) − I'. Uz E(I') = o(X²) (§8.12) aritmetički dio Vaughanove podjele je, do o(X²), **sam polazni problem**. Vaughan u sektorima d ≥ X^{1/2+ε}U² ne reducira ništa.

**(4) NUMERIKA (`v12.log`, X do 2^24 preko ψ).**

| X | C_N | E/X² | (C_N)²/X | srednji kvadrat od (Δ(n) − 2Δ(n/2)), podijeljen s X | max\|Δ\|/√X |
|---|---|---|---|---|---|
| 2^16 | −221 | 2.41 | 0.75 | 0.330 | 0.69 |
| 2^20 | −5246 | 27.70 | 26.2 | 0.252 | 0.71 |
| 2^22 | −126 | 1.27 | 0.004 | 0.316 | 0.75 |
| 2^24 | −17911 | 17.95 | 19.1 | 0.279 | 0.97 |

- E je dominiran s X·C_N², dakle fluktuacijom Σ μ log do 2X.
- ψ-dio je stabilan na ≈ 0.3·X, tj. tačno na RH veličini.
- Sve je konzistentno s RH. To je numerika, ne dokaz.

**Zaključak (iskreno).** Ovo je **egzaktna redukcija**, ne dokaz RH:
- za koeficijente μ·log na punom rasponu MBR energija *jeste* srednji kvadrat greške PNT-a, plus C_N²;
- svaki put kroz ovu energiju mora proći kroz RH-snagu za ψ i za Σ μ log;
- nema "besplatne" uštede iz kvadratnih valova, Vaughana ni pravougaonika.

Smislen nastavak su samo koeficijenti a_d koji **nisu** μ·log (Báez-Duarte/Nyman–Beurling aproksimanti s mollifierom). Kod njih ova identifikacija ne važi, a energija nije a priori ψ. **RH nije dokazana.**

### 8.14 Primitivne frekvencije i rezidualni cilj G_X (vanjski paket, nezavisno provjeren; `primitive/`)
**Izvor:** paket `MBR-primitive-spectral` koji je dostavio operater (radni naziv drugog agenta). Ja sam ga provjerio, vidi `primitive/REPLAY.md`.

**LEAN (5 lema, replay je tačan do bajta):**
- `freq_separation`: razlika |a/2q − b/2r| ≥ 1/(2qr).
- `dyadic_freq_separation`: u dijadskom pojasu razmak je ≥ 1/(8Q²).
- `dyadic_g_bounds`: granice za g iz D < qg ≤ 2D.
- `dyadic_reciprocal_mass`: Σ 1/g ≤ 1.
- `dyadic_group_bound`: |B_q| ≤ A.

**PAPIR (pročitao sam i provjerio korak po korak):**
- *Grupisanje.* r_d ima Fourierove koeficijente 2/(πih) za neparno h. Uz g = gcd(h, d), h = ga, d = gq je ova podjela jedinstvena, pa koeficijent primitivne frekvencije a/(2q) iznosi (2/(πi))·B_q/a, gdje je B_q = Σ_{g neparan, D<gq≤2D} w_{gq}/g.
- *Dva bezuslovna sektora.* Montgomery–Vaughanov veliki sito sa razmakom 1/(8Q²) pokriva:
  - male nazivnike q ≤ X^{2/3};
  - velike brojnike |a| > Q³/X².
  
  Zajedno daju O(A²X²log²X) po dijadskom intervalu. Aritmetika tu ne igra ulogu.
- *Prijenos (Plancherel).* ∫_X^{2X}|T_res|² ≤ (π/2δ)²·G_X uz δ = 1/(4X). Provjerio sam faktor sin(πδt)/(πt) ≥ 2δ/π na [X, 2X]. Numerički drži (vidi REPLAY).

**Preostali cilj:** G_X ≪_ε X^ε. To je **dovoljan** uslov, ali nije dokazano da je i potreban.
- Za w = μ·log·bump i a = 1, G_X je srednji kvadrat kratkih težinskih zbirova μ dužine ≈ D²/X na visini D.
- To je *agregatna* kvadratna ocjena (Selbergov tip), dakle slabija od tačkastog poništavanja na svakom intervalu.
- Ocjena srednjeg kvadrata na nivou kvadratnog korijena za kratke intervale je, po mom znanju, bezuslovno poznata samo s o(1) ili log-uštedom. To navodim iz literature i ovdje nisam provjeravao.

**Prihvaćene ispravke ranijih sekcija:**
1. §8.9: "RH daje kvadratni korijen za μ na intervalu" vrijedi samo u srednjem kvadratu, ne za svaki kratki interval. Heuristika ljuski nije dokazana ekvivalencija, a dekorelacija ljuski nije dokazana. Oznaka HEURISTIKA ostaje.
2. §8.12: za pomaknute intervale vrijedi |⌊(b+L)/m⌋ − ⌊b/m⌋ − L/m| = |{b/m} − {(b+L)/m}| < 1. Konstanta zato ostaje U², a ne 2U².
3. Preklapanje §8.12 (d ≥ X^{1/2+ε}U²) sa malim sektorom (X^{2/3}) traži U² ≤ X^{1/6−ε}. Iznad U vrijedi II' = μ − I', u skladu s §8.13(3).

**RH nije dokazana.** Spektralna redukcija i transfer na globalni MBR detektor nisu u Leanu.

### 8.15 Rast rezidualnog cilja G_X (`primitive/gx_growth.py`, NUMERIKA)
Koeficijenti su w = μ·log·bump, a kontrola su Rademacherovi znakovi na istom squarefree nosaču. Faktor 2/(πi) je izostavljen, isto kao u `verify_spectral.py`. Računa se sweep po krajevima prozora u O(M log M).

| X | D | M (frekvencije) | G_X (μ) | G_X (slučajni) |
|---|---|---|---|---|
| 2^12 | X^{0.75} | 2 222 | 0.278 | 0.270 |
| 2^14 | X^{0.75} | 15 196 | 0.484 | 0.583 |
| 2^16 | X^{0.75} | 66 522 | 0.357 | 1.131 |
| 2^18 | X^{0.75} | 245 844 | 0.569 | 0.357 |
| 2^20 | X^{0.75} | 845 324 | 0.463 | 0.232 |
| 2^22 | X^{0.75} | 2 773 832 | 0.370 | 0.410 |
| 2^12 | X^{0.9} | 414 640 | 2.62 | 1.35 |
| 2^14 | X^{0.9} | 5 513 376 | 3.87 | 3.25 |
| 2^16 | X^{0.9} | 37 858 582 | 2.84 | 1.48 |

- G_X za μ ne raste od 2^12 do 2^22 i ostaje ograničen, konzistentno s G_X ≪ X^ε.
- Slučajni znakovi daju istu veličinu. Cilj G_X ≪ X^ε je dakle tipa "μ se ponaša kao slučajni znakovi u srednjem kvadratu": to je generičko poništavanje kvadratnog korijena, bez dodatne aritmetičke strukture koju bi trebalo iskoristiti.
- Ograničenja:
  - za D = X^{0.9} postoje samo tri skale (memorija);
  - ovo je numerika do 2^22 i ne isključuje sporiji rast (npr. log);
  - ni na koji način ne dokazuje G_X ≪ X^ε.
- **RH nije dokazana.**

### 8.16 Granica za neizračunati rep: U/(T+1) + J/((T+1)(T+2)) (`scripts/tail/check_tail.py`, egzaktno; PAPIR)
Prijedlog je operaterov, a nezavisna provjera moja.

**Postavka.** Neka je r(n) = 1 + Σ_d a_d·u_d(n), gdje je u_d(n) = (n mod d)/d i Σ a_d/d = −1. Neka je U = mean_period(r²), a J = ½Σ|a_d|·d + ¼Σ_{d,e}|a_d a_e|·lcm(d,e), gdje se u J zbraja po uređenim parovima, uključujući d = e.

**Tvrdnja.** |Σ_{n>T} r(n)²/(n(n+1)) − U/(T+1)| ≤ J/((T+1)(T+2)).

**Dokaz (PAPIR).**
1. Za periodičan niz f s vrijednostima u [0, 1], srednjom vrijednošću m i periodom P, zbir od f − m preko bilo kojeg prozora je ≤ min(k(1−m), (P−k)m) ≤ P/4, gdje je k ostatak dužine prozora mod P.
2. Članovi 2a_d·u_d i a_d a_e·u_d u_e zato daju ½|a_d|d i ¼|a_d a_e|·lcm(d,e) po uređenom paru. Odatle je |Σ_{T<m≤n}(r² − U)| ≤ J.
3. Abelova sumacija s w(n) = 1/(n(n+1)) daje w(n) − w(n+1) = 2/(n(n+1)(n+2)), a Σ_{n>T} 2/(n(n+1)(n+2)) = 1/((T+1)(T+2)).

**Egzaktna provjera.** Primjer: a₂…a₆ = (−1, −1, 0, −1, 1/5), T = 1000, period 60.
- Σ a_d/d = −1 i U = 31/150, egzaktno.
- Isti U daje i formula Cov(u_d, u_e) = (gcd(d,e)² − 1)/(12de). Sama formula je potvrđena za sve d, e ≤ 30, bez izuzetka.
- J = 1393/50 = 27.86. Egzaktni supremum zbira po prozorima je J* = max S − min S = 92/75.
- Granice:

| veličina | vrijednost |
|---|---|
| stara granica (1 + Σ\|a\|)²/(T+1) | 0.0176224 |
| U/(T+1) + J/((T+1)(T+2)) | 0.00023424 |
| U/(T+1) + J*/((T+1)(T+2)) | 0.000207683 (≈ 84.9× niže od stare) |
| stvarni rep (digamma, 40 cifara) | 0.000206464462271 |
| \|rep − U/(T+1)\| | 4.26·10⁻⁹ ≤ J*/den = 1.22·10⁻⁶ |

**Doseg.**
- Ovo je certifikat za **jedan** konačni kandidat. Ne dokazuje konvergenciju.
- Cilj "za svako k naći konačne koeficijente s certificiranim rezultatom < 2⁻ᵏ" je diskretni Nyman–Beurling/Báez-Duarte kriterij. Prema literaturi je ekvivalentan RH; ovdje to nisam ponovo provjeravao.
- Taj korak se zato ne može dobiti tablicom ni optimizacijom za mala k. Za opće k potreban je konstruktivni argument koji je sam po sebi RH-snage.
- Leme još nisu u Leanu. **RH nije dokazana.**

### 8.17 Centrirani detektor i povratni dyadički transfer (LEAN, 2026-12-08)

Za W_X=[X,2X), V_X(f)=Σ(f−mean)^2, Rf(n)=f(n)−2f(⌊n/2⌋), dokazano je V_X(full_N)=4V_X(Rψ) kad N≥2X; cutoff konstanta C_N nestaje egzaktno. Povratna kontrakcija √V_X(f)≤(√V_{2X}(f)+√V_{2X}(Rf))/√8 i njen geometrijski transfer uz eksplicitni terminal A_j→0 su u Leanu. Preklapajući prozor W_{3Y} kontroliše razliku sredina W_{2Y},W_{4Y} preko njihovih varijanci. Paritetni ostatak Rψ−R(ψ−id) je egzaktan. Oba modula prolaze trust=0 i leanchecker exit 0; 15 ispisa standardnih aksioma. Vidi MBR817_REPLAY.md. Aritmetička ograda centriranog reziduala, terminal iz PNT i transfer sredina još otvoreni; nije dokazana RH niti tvrdimo novu bezuslovnu nultu prugu.

**Dopuna §8.17 (LEAN):** `MbrCenteredTerminal.lean` dokazuje `reverseScale_tendsto_zero_of_sublinear`: za X>0 i svaki niz f s ∀η>0 ∃N ∀n≥N |f(n)|≤ηn, A_j=√V_{2^jX}(f)/(√8)^j→0. `dyadic_variance_inverse_of_sublinear` zato ne treba zasebnu terminalnu hipotezu. Četiri auditirana teorema, trust=0 i leanchecker exit 0, standardni aksiomi. Ostaje formalna PNT instanca za ψ−id, kvantitativni transfer i stvarna aritmetička ograda. RH OPEN.

**Kvantitativna dopuna §8.17 (LEAN):** `MbrCenteredPower.lean` daje inverz sa q=2^a/√8<1 i konstantom Cq/(1−q); paritetni ostatak dodaje 1 rezidualnoj konstanti. `MbrCenteredMean.lean` dokazuje da za a>1/2 varijanca na svim prozorima kontrolira lokalne sredine geometrijskim lancem od W_2, pa se dobija puna energija E_X(ψ−id)≤(D²+L²)X^(2a) na dyadičkim X=2^(j+1), uz eksplicitnu sublinearnost i pretpostavljenu aritmetičku ogradu √V_X(Rψ)≤CX^a, 1/2<a<3/2. Oba modula trust=0 i leanchecker exit 0, 12 standardnih ispisa aksioma. PNT instanca, stvarna rezidualna ograda i analitički most ostaju otvoreni. Vidi MBR817_REPLAY.md; RH nije dokazana.

**Diskretni Mellinov kriterij (LEAN):** `MbrCenteredMellin.lean` dokazuje sumabilnost Σ_{n≥2}|ψ(n)−n| n^(−σ−1) za σ>a−1/2 pod ranijim eksplicitnim uslovima. Dokaz koristi Cauchy–Schwarz na prozoru, egzaktno razlaganje konačnog prefiksa i geometrijsku majorantu. Četiri auditirana teorema, trust=0 i leanchecker exit 0, standardni aksiomi. Ovo još nije analitičko produženje ζ'/ζ; stvarna rezidualna ograda ostaje otvorena. RH OPEN.

### 8.18 Direktna Abelova transformacija reziduala (2026-12-08)

`MbrResidualAnalytic.lean` dokazuje direktno: iz √V_X(Rψ)≤CX^a za sve X>0, a>1/2, slijedi apsolutna Mellin sumabilnost samog Rψ i holomorfnost F(s)=Σ_{n≥2}Rψ(n)(n^(−s)−(n+1)^(−s)) na Re s>σ>a−1/2. Nema PNT niti sublinearnosti u hipotezama. Lean trust=0 i leanchecker exit 0, šest standardnih ispisa aksioma. Papirni nastavak: F=(1−2^(1−s))(−ζ'/ζ) na Re s>1; nakon množenja sa ζ, analitički identitet i red nule daju uslovnu nenultost za σ<Re s<1. Taj most nije još u Leanu; stvarna aritmetička ograda nije dokazana. Vidi `MBR_DIRECT_ANALYTIC_REPLAY.md`. RH OPEN.

**Konačni aritmetički most (LEAN):** `MbrResidualAbelIdentity.lean` dokazuje egzaktni Abelov identitet sa terminalom Rψ(N)(N+1)^(−s), parno reindeksiranje i konačnu razliku von Mangoldtovih Dirichletovih suma s faktorom 2^(1−s). Sedam ispisa standardnih aksioma, trust=0 i leanchecker exit 0. Prelaz na beskonačni red i dokaz nenultosti još otvoreni; stvarna rezidualna ograda OPEN.

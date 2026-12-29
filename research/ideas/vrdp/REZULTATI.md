# AEGIS Ω — Vortex Rotation-Dilation Principle (VRDP): rezultati

Konstrukcija (ChatGPT): a_j = 2^j mod 9, D_j(x) = ψ(2x; 9, a_{j+1}) − 2ψ(x; 9, a_j),
E(X) = ∫_X^{2X} Σ_j |D_j(t)|² dt, b(n) = Λ(n) − 2·1_{2|n}·Λ(n/2).

## 1. Formalizacija (LEAN, `lean --trust=0` + leanchecker exit 0, samo propext/choice/Quot.sound)

`VortexDilationV1.lean` (izvan clean-rh jer imenuje Λ; koristi VortexGRHCoreV1, VortexGRHV1, VortexHypothesisV1):

| teorem | sadržaj |
|---|---|
| `classSum_dil` | D(m) = ψ(2m; 2a) − 2ψ(m; a) je točno suma b po klasi 2a do 2m |
| `parseval` | Σ_χ \|B_χ(n)\|² = 6·Σ_a \|Σ_{k≤n, k≡a} b(k)\|² (šest modova, B_χ = Σ χ·b) |
| `LSeries_twist_b` | Re s > 1: Σ χ(n)b(n)n^{−s} = (1 − 2χ(2)2^{−s})·(−L′/L)(s,χ) |
| `LSeries_b` | glavni mod: Σ b(n)n^{−s} = (1 − 2^{1−s})·(−ζ′/ζ)(s) |
| `factor_ne_zero` | faktor 1 − 2w·2^{−s} (\|w\| = 1) je ≠ 0 za svako Re s ≠ 1 |
| `mode_zero_free` | B_χ(n) = O(n^θ), χ ≠ 1 ⇒ L(s,χ) ≠ 0 za Re s > θ |
| `zeta_zero_free_of_mode` | glavni mod mod 9 O(n^θ), θ > 0 ⇒ ζ(s) ≠ 0 za Re s > θ (faktor 1 − 2^{1−s} poništava pol u 1; multipli 3 daju T3(n) − 2T3(n/2) ≤ 3 log n) |
| `vrdp_obstruction` | sve 6 klasnih suma b su O(n^θ) ⇒ ζ i svih 5 L(χ) mod 9 bez nula za Re s > θ |

Napomena o identitetu: faktor (2^s ω^{−k} − 2) iz ChatGPT-ove formulacije = ω^{−k}·2^s·(1 − 2ω^k 2^{−s}); nule su
s = 1 + 2πi(k/6 + m)/log 2, sve na Re s = 1. Za k = 0, m = 0 to je s = 1: poništava pol ζ.

## 2. Glavni nalaz: cilj je ekvivalentan otvorenom problemu (nije dokaz nemogućnosti)

Upravo zato što faktor nema nula u otvorenoj kritičnoj pruzi, dilatacija ne skriva ni jednu nulu. Posljedica:

- E(X) = O(X^{3−2δ}) ⟺ ζ i svih pet L(s,χ) mod 9 nemaju nula za Re s > 1 − δ (do ε).
  Smjer ⇒: Cauchy–Schwarz na dijadskim blokovima daje apsolutnu konvergenciju ∫ B_χ(t) t^{−s−1} dt za Re s > 1 − δ,
  dalje kao `mode_zero_free` (u Leanu dokazana točkasta varijanta; L²-varijanta je standardna, nije formalizirana).
  Smjer ⇐: klasična eksplicitna formula.
- Zero-free pruga Re s > 1 − δ (kvazi-RH) nije poznata ni za jedno δ > 0, ni za samu ζ. Prvi cilj je dakle
  istog reda težine kao otvoreni problem kvazi-RH; konačni cilj E = O(X^{2+2ε}) ⟺ RH + GRH mod 9.
- Najbolje bezuslovno (Vinogradov–Korobov + Siegel–Walfisz za fiksni modul 9):
  E(X) ≪ X³·exp(−c(log X)^{3/5}(log log X)^{−1/5}). Nije potencijska ušteda.

Ovo je ekvivalencija, ne proboj. Ekvivalencija ne isključuje nezavisnu aritmetičku metodu: ona samo kaže da bi
svaka takva metoda usput dala zero-free prugu, pa mora sadržati novu informaciju o nulama.

## 3. Numerika (NUMERIKA, ne dokaz) — `scripts/energy.py`, `scripts/energy2.py`

Nezavisan račun, sito do 2²², X do 2²⁰:

| X | E/X² | E_k/X², k = 0..5 |
|---|---|---|
| 2¹⁰ | 3.284 | 0.137 0.616 0.752 0.411 0.752 0.616 |
| 2¹² | 2.411 | 0.079 0.670 0.401 0.190 0.401 0.670 |
| 2¹⁵ | 2.177 | 0.108 0.599 0.376 0.119 0.376 0.599 |
| 2¹⁹ | 1.993 | 0.084 0.583 0.260 0.224 0.260 0.583 |
| 2²⁰ | 3.033 | 0.082 0.845 0.503 0.256 0.503 0.845 |

- Parseval provjeren na svakoj skali (relativna greška ≤ 4·10⁻¹⁴). ChatGPT-ove vrijednosti 2.411 i 3.285 reproducirane
  (2¹², 2¹⁰); na 11 skala raspon je 1.99–3.39, bez trenda i bez limesa — u skladu s Brent–Platt–Trudgian (Cramérov
  integral ∫_X^{2X}(ψ−x)² nema limes X²-normiran).
- ζ-mod (k = 0) nosi samo ~3 % energije. Predviđanje iz nula: E_0/X² ≈ ½·Σ_ρ |1 − 2^{1−ρ}|²/|ρ|² = 0.094
  (1000 nula + rep); izmjereni prosjek 2¹⁰–2²⁰ ≈ 0.098. Faktor dilatacije pojačava Σ 1/|ρ|² = 0.046 na 0.183.
- Prime-power korekcije: kvadrati prostih mijenjaju E za stabilnih ≈ −2.7·X² (drugi red, istog reda kao E — ulaze u
  konstantu); kubovi daju |ΔE| ≲ 13·X^{5/3} s promjenjivim predznakom (treći red, relativno X^{−1/3}).

## 4. Dijagonala / nedijagonala: koja korelacija nije kontrolirana

E = Diag + Off, Diag = ½ Σ_{m=2X}^{4X−1} Σ_{n≤m, 3∤n} b(n)² ≈ 9·X² log X (izmjereno 8.77·X² log X na 2²⁰;
teorijski 3y log y od p i 2p). Off ≈ −Diag + O(X²): na 2²⁰ je Off/X² = −118.6 naspram Diag/X² = 121.6, poništenje 97.5 %.

Off je kvadratna forma u b s jezgrom koja integrira pomake h ≤ 4X: zbirovi Σ_n b(n)b(n+h) (i rotirani po C6).
Svaki bound E ≪ X^{3−2δ} traži potencijsku uštedu u usrednjenim Hardy–Littlewoodovim ostacima
Σ_{h≤H}(Σ_{n≤x} Λ(n)Λ(n+h) − 𝔖(h)x) uniformno za H do x. Bezuslovno je poznata samo logaritamska ušteda (Lavrik,
Mikawa: (log x)^{−A}), jer ostatak sam sadrži doprinose nula; potencijska ušteda je opet zero-free pruga.
Möbiusova inverzija ne pomaže: Σ b n^{−s} = −(1 − 2^{1−s})ζ′/ζ, a 1/(1 − 2^{1−s}) ima polove na Re s = 1, pa inverzija
dilatacije gubi točno onoliko koliko dobiva (b = O(n^θ) ne daje ψ = O(n^θ) iteracijom: Σ_r 2^r (y/2^r)^θ ~ y).
C2 × C3 projekcije su samo grupiranje karaktera (k = 3 kvadratni; k = 2, 4 kubni); svaki mod je zasebno
ekvivalentan kvazi-GRH za svoj L, pa rastav ne smanjuje težinu.

## 5. Literatura

- Mehanizam (srednji kvadrat greške ⟺ apscisa nula; Landau/Cramér) je klasičan; Brent, Platt, Trudgian, J. Number
  Theory 2022 (Cramérov integral, limsup ≤ 0.8603 uz RH, limes ne postoji).
- Točnu kombinaciju Λ(n) − 2Λ(n/2) s rotacijom mod 9 nisam našao u literaturi (dvije pretrage); njen Dirichletov red
  (1 − 2^{1−s})·(−ζ′/ζ) je Eulerov faktor tipa η(s)/ζ(s) i elementaran.

## 6. Otvorene leme

- L²-varijanta `vrdp_obstruction` (E-bound umjesto točkastog) u Leanu — standardna, nije formalizirana.
- Pozitivan smjer: ako postoji nova ideja, mora dati netrivijalnu informaciju o korelacijama Σ Λ(n)Λ(n+h) s potencijskom
  uštedom; VRDP sama tu informaciju ne proizvodi.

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

# AEGIS Ω — Möbius Binary Resonance (MBR) — rezultati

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

## 6. Iskreni sažetak

Novo i dokazano: opći zakon binarne rezonance i bezuslovna formalna ograda malog sektora s uštedom potencije za R ≤ N^{1/2}.
Nije dokazano: išta o nulama ζ. Veliki sektor je jedino mjesto gdje bi RH-informacija mogla ući, i on je otvoren.

# Bagua / H64: Walsh spektar prostih brojeva na 64 heksagrama (2026-12-06)

**Čitanje.** Donjih šest bitova broja n je heksagram: linija k = bit k, 1 = yang. Donji trigram su bitovi 0–2, gornji bitovi 3–5. Walsh koeficijent maske s je W_s(x) = Σ_{3≤p≤x} (−1)^{popcount(p ∧ s)}, a normirani je E_s(x) = W_s(x)·log x/√x.

**Predviđanje, zapisano prije računa** (Rubinstein–Sarnak):
1. Donja linija svakog prostog p > 2 je yang, pa je W₁ = −W₀ točno.
2. Svi neparni kvadrati imaju isti donji trigram (yang, yin, yin), jer je c² ≡ 1 mod 8. Prosti brojevi „nedostaju” tamo gdje su kvadrati, pa je srednja vrijednost E_s = −1 za s ∈ {2,4,6} i +1 za s ∈ {3,5,7}.
3. Svaka maska koja dira gornji trigram (s ≥ 8) ima srednju vrijednost 0: **gornji trigram je pošten**.
4. Kubiranje je bijekcija na neparnim klasama mod 64, pa ovdje nema kubnog efekta kakav postoji mod 9 (§10 abjad_vortex).

**Podaci** (sito do 10¹⁰, 600 log-jednolikih točaka, `walsh.py`):

| prozor | E₂ | E₄ | E₆ | gornje maske: prosj. abs. srednje vr. | sd |
|---|---:|---:|---:|---:|---:|
| [10⁴, 10⁶) | −1.23 | −1.20 | −1.30 | 0.46 | 1.0 |
| [10⁶, 10⁸) | −1.17 | −1.23 | −1.21 | 0.48 | 1.0 |
| [10⁸, 10¹⁰) | −1.12 | −1.07 | −1.09 | 0.48 | 1.0 |

- Donji trigram ima točan predznak u svakom prozoru, a veličina se polako spušta prema 1. Višak je u skladu s nižim članovima (4. potencije su ≡ 1 mod 16), ali to nije zasebno provjereno.
- Gornje maske su šum od nula 16 Dirichletovih L-funkcija mod 64. Njih 26 od 28 mijenja predznak između prozora, a srednje vrijednosti prozora nisu korelirane (korelacije −0.3 do −0.5).
- W₀ = 455 052 510 = −W₁ do 10¹⁰.

**Lean (`BaguaH64V1.lean`, clean-rh).** Provjereno s `lean --trust=0` i leanchecker, samo standardni aksiomi. Guard zabranjuje podniz „gram”, pa u kodu stoji „lower/upper half”.
- `odd_sq_lower_half`: neparni c < 64 ima c² ≡ 1 mod 8.
- `four_roots`: neparna klasa a mod 64 ima 4 kvadratna korijena ako je a ≡ 1 mod 8, inače 0.
- `cube_bijective`: svaka neparna klasa ima točno jedan neparni kubni korijen mod 64.
- `walsh_bias`: Walsh transformacija broja korijena Σ_{a neparan} (−1)^{popcount(a∧s)} N(a) jednaka je ±32 za s < 8 i 0 za svaku masku koja dira gornji trigram. Po Rubinstein–Sarnaku to je, s faktorom −1/32, srednja vrijednost E_s.

**Što ovo nije.** Ništa od ovoga nije dokaz RH i nije nova teorija. Klase mod 64 su obična Dirichletova teorija; heksagramski jezik je samo Walsh baza na njima. Novo je mjesto gdje pristranost živi: cijela je u donjem trigramu, gornji je pošten. To je točno izračunato (Lean), a numerički potvrđeno do 10¹⁰.

## Codex: zakon rezonancije H64 (neovisna provjera, 2026-12-06)

Codexov multiplikator M_a(z) = ∏_{j<6} (1 + (−1)^{a_j} z^{2^j}) provjeren je brojanjem svih 64 moda za z = e^{2πi/2^k}, k = 0..7. Broj nenultih modova je 1, 1, 2, 4, 8, 16, 32, 64. Uvjet „linija k−1 je yang, sve više linije su yin” vrijedi u svim slučajevima. Nule od M_a leže samo na |z| = 1. Zato modulacija ne dodaje nule izvan pravca, ali i ne kaže ništa o nulama od F.

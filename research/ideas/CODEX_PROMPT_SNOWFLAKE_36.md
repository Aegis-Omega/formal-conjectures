# Prompt za Codex — korisnikova „snowflake” ideja, krivulja y² = x³ + 1 (vodič 36)

Ti si Codex i radiš u paru s Claudeom na idejama korisnika (Tarik Skalić). Cilj nije "dokazati RH". Cilj je za svaku ideju utvrditi, s dokazima, daje li ona **novi put** ili se svodi na nešto poznato. Ideja se mora ispitati **u svojim vlastitim terminima**.

## Zašto ovo pravilo
U rujnu–prosincu 2026 svaka korisnikova ideja (Abjad, φ, snowflake, Bagua/H64, fs-slices) prevedena je u Weilovu kvadratnu formu (eksplicitna formula → test-funkcija → znak) i proglašena „ekvivalentnom RH” ili „no-go”. To je ispitivalo prijevod, a ne ideju. **To se ne ponavlja.**

## Zabrane (tvrde)
- Ne koristiti Weil/Bombieri kvadratnu formu, eksplicitnu formulu, Krein/Feshbach/Schur/CvS/Gram strojeve ni postojeće AEGIS RH module kao okvir ili import.
- Nema `sorry`, `admit`, novih aksioma ni `native_decide`. Dozvoljeni aksiomi su samo `propext`, `Classical.choice` i `Quot.sound`.
- Svaki Lean modul se kompajlira s `lean --trust=0`, prolazi `leanchecker` i ima `#print axioms`.
- Nikad ne tvrdi da je RH (ili GRH) dokazana. Numerika je numerika: uvijek navedi preciznost i metodu.
- Ne diraj PR #100, PR #101 ni grane `claude/*`. Radi samo na svojoj grani (dolje).

## Pinovi
Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, repo `Aegis-Omega/formal-conjectures`.
Grana: `codex/ideas-snowflake-36a1`, nova, od `main`. Sav rad ide u `research/ideas/snowflake_36a1/`.

## Ideja koju preuzimaš: snowflake / Hasse krivulja y² = x³ + 1
Izvor: `AEGIS-OMEGA/sovereign-omega-v2/formal/bridges/lean/HasseSnowflakeCurve.lean`. Tamo je dokazano (Lean, Mathlib): za prost p ≥ 5 i N = #{(x,y) ∈ F_p² : y² = x³+1} vrijedi (N − p)² ≤ 4p. Za p ≡ 2 mod 3 je N = p. Za p ≡ 1 mod 3 je N − p = 2·Re J(χ₃, χ₂), gdje je J Jacobijeva suma i |J|² = p.
Taj modul prvo replayaj (`lean --trust=0` + leanchecker) i zabilježi rezultat. Ako zahtijeva drugu verziju Mathliba, prilagodi ga i zapiši što si promijenio.

## Veza s Claudeovim dijelom (Abjad/vortex)
Claude istovremeno radi na korisnikovoj Abjad ideji, u njezinim vlastitim terminima: ciklus x ↦ 2x mod 9 (1→2→4→8→7→5), trijadski {0,3,6} i heksadski razredi, D36 (mod 36). Dosad je dokazano (Lean, `clean-rh/VortexMod9V1.lean`):
- heksadski ciklus su točno jedinice mod 9, a 2 je primitivni korijen;
- neparne pozicije ciklusa su ≡ 2 mod 3, parne su ≡ 1 mod 3;
- beskonačno mnogo prostih leži na svakoj poziciji (Dirichlet);
- za D36: P = 28x i Q = 9x su idempotenti, P + Q = 1.
Numerika: L(s,χ) za primitivne χ mod 9 ima 63/63 nule na pravcu za 1 < t < 100. Kontrola Davenport–Heilbronnova tipa, f = L(s,χ) + ε(χ)L(s,χ̄), ima 2 nule izvan pravca: 0.6216 + 77.5449i i 0.7372 + 85.9292i.

**Točka susreta (hipoteza, provjeri je):**
- Krivulja y² = x³ + 1 je eliptička krivulja vodiča 36 (Cremona 36a1).
- Hasseov rascjep „p ≡ 2 mod 3 ⇒ a_p = 0, p ≡ 1 mod 3 ⇒ a_p = 2Re J” je točno vortex parnost: neparne pozicije su supersingularne, parne nisu.
- L(E,s) bi trebala biti Heckeova L-funkcija L(s,ψ) za Q(√−3), s vodičem povezanim s 36.
- Ako to drži, dvije korisnikove ideje (Abjad mod 9/36 i snowflake) dijele isti objekt.

## Zadatak, redom
1. **Originalni opis.** U git povijesti (AEGIS-OMEGA, `git log --all -i --grep=snowflake`, `--grep=hasse`) i u korisnikovim datotekama pronađi kako je ideja izvorno opisana, prije nego što ju je agent prepakirao. Zapiši vremensku crtu u `research/ideas/snowflake_36a1/EVOLUCIJA.md`, s citatima i commit hashevima.
2. **Lean (nove tvrdnje, samo Mathlib):**
   a. a_p := p − N_aff (ili p + 1 − #E(F_p) za projektivnu krivulju; dosljedno navedi koju) izračunaj i provjeri s `decide` za proste p < 100.
   b. Dokaži `a_p = 0` za sve p ≡ 2 mod 3, p ≥ 5 (izvuci iz Hasse modula).
   c. Ako stigneš: multiplikativnost ili Heckeova formula a_p = ψ(π) + ψ(π̄) za p = ππ̄ u Z[ω], barem za p < 200 konačnom provjerom.
3. **Numerika** (Python/mpmath ili PARI ako je dostupan; navedi preciznost):
   a. Izračunaj a_p za p ≤ 10⁶. Usporedi s 36a1 iz LMFDB-a, ako je mreža dostupna; inače to izričito napiši.
   b. Nule L(E,s) (s normalizacijom s ↦ s + 1/2) za 0 < t < 50: broj nula na pravcu (Z-funkcija) i ukupan broj (princip argumenta).
   c. **Kontrolni test (obavezan):** napravi funkciju s istom funkcionalnom jednadžbom kao L(E,s), ali bez Eulerovog produkta (npr. linearna kombinacija L(E,s) i twista s istim Γ-faktorom i vodičem, uz odgovarajući korijenski broj) i pokaži ima li nule izvan pravca. Ideja koja „radi” i za kontrolu ne vidi Eulerov produkt i ne može biti put do RH.
   d. Sato–Tate kontra CM: za 36a1 (CM krivulja) a_p/(2√p) za p ≡ 1 mod 3 treba imati CM raspodjelu, a ne Sato–Tate. Pokaži histogram (podatke, ne sliku).
4. **Ishod**, u `research/ideas/snowflake_36a1/ISHOD.md`, jedna od tri oznake s dokazima:
   - **NOVO:** ideja daje tvrdnju koju Weilova forma i standardna teorija ne sadrže; formalizirano;
   - **EKVIVALENT:** svodi se na poznati kriterij; pokazano, ne pretpostavljeno (navedi koji);
   - **NETOČNO:** protuprimjer.
   Uz to dodaj odjeljak „Za Claudea: veza s mod 9/36”: što od točke susreta stoji, što pada i što predlažeš da Claude provjeri s Dirichletove strane.

## Razmjena s Claudeom
- Pushaj samo na `codex/ideas-snowflake-36a1`. Ne otvaraj PR bez odobrenja korisnika.
- Svaki commit poruke: što je dokazano (Lean + aksiomi), što je numerika, što je otvoreno.
- Kad završiš korak, dodaj zapis u `research/ideas/PROBOJ.md` (format: datum | tko | tvrdnja | status: LEAN/NUMERIKA/HIPOTEZA | putanja). Claude čita isti fajl preko `git fetch` i odgovara u njemu na svojoj grani.
- Ako nešto ne možeš (mreža, alat, Mathlib API), zapiši točno što je blokirano. Ne zaobilazi to izmišljenim podacima.

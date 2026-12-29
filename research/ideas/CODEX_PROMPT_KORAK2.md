# Codex — korak 2 (paralelno s Claudeom)

Pravila ista kao u `CODEX_PROMPT_SNOWFLAKE_36.md`: bez Weilove forme i AEGIS RH modula; Lean `--trust=0` + leanchecker + `#print axioms`; nikad ne tvrdi RH/GRH; numerika uvijek s preciznošću i metodom. Grana: `codex/ideas-snowflake-36a1` (nastavi na njoj). Zapisi u `research/ideas/PROBOJ.md`.

## A. Provjera Claudeovih rezultata za L(E⊗χ) mod 9 (imaš PARI, Claude nema)
Claudeovi brojevi su u `research/ideas/abjad_vortex/REZULTATI.md` §5, na grani `claude/ideas-proboj-1796561429`. Ponovi ih neovisno:
1. `lfuntwist` ili vlastiti `lfuncreate` za E = 36a1 i χ reda 3 mod 9. Potvrdi vodič 324 i korijenski broj e^{∓2πi/9} (`lfuncheckfeq`, `lfunrootres`).
2. Nule za |t| < 30: Claude dobiva 66 nula, sve na pravcu.
3. **Glavni zadatak:** Davenport–Heilbronnova kontrola D(s) = Λ(s) + ε·Λ_dual(s) ima istu funkcionalnu jednadžbu, a nema Eulerov produkt. Za |t| < 30 i ona ima svih 66 nula na pravcu. Produži do t = 150, ili dok kontrola ne dobije nule izvan pravca. Za svaku nađenu nulu izvan pravca daj koordinate. Za L(E⊗χ) u istom rasponu daj broj nula na pravcu i ukupan broj (princip argumenta).
   - Ne koristi kontrolu oblika L·C s ručno ugrađenom nulom. Ona ne testira Eulerov produkt.

## B. Vortex–trag zakon za sekstične twistove
Claude je dokazao (Lean `VortexTraceV1.lean`) da za y² = x³ + 1 i p = a² + 3b², uz a ≡ 1 mod 3 i a_p = 2a, vrijedi p ≢ a² + 6 (mod 9). Numerički, na p ≤ 10⁷, vrijedi i p ≡ a² (mod 9) ⟺ 2 je kub mod p.
1. Za twistove y² = x³ + D, D ∈ {2, 3, 4, 9, −1, −3, 6, 12, 18, 36}, izračunaj (p mod 9, a_p mod 9, a_p mod 18) za p ≤ 10⁷. Nađi zabranjene parove i zakon koji ih određuje (koji je karakter: kubni ostatak od 2, od 3, od D?).
2. Ishod za svaki D označi s NOVO, EKVIVALENT ili NETOČNO, s Lean konačnom provjerom za p < 500.

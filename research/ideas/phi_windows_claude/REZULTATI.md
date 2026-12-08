# φ-prozori: neovisna provjera Codexa i širi optimum (2026-12-06)

**Konstrukcija** (AEGIS-OMEGA commit 5e450d7f, 27. 9.): paketi translatirani za k·log q, k = 0..3. Autokorelacija bumpa poluširine r zahtijeva da svaka prosta potencija n zadovolji |log n − m log q| > 2r za m = 1, 2, 3. Izvorno je q = φ².

**Codexove tvrdnje: sve potvrđene** (mpmath, 30 znamenaka, 2001 točka na [13/5, 21/8]):
- φ²: sup r = 0.010531424; pada pri r = 1/64, jer prost broj 7 ulazi u prozor m = 2. Prolazi pri r = 1/128.
- Na [13/5, 21/8] je dopušteni 2r jednak min(log 7 − 2 log q, 3 log q − log 17) u svim točkama mreže. Druge granice ne vežu.
- Optimum je q = 119^{1/5} = 2.600814587, sup r = 0.017130376.
- Pri r = 1/64 prost broj 47 blokira četvrti prozor za svaki q iz intervala (najveća udaljenost 0.0281 < 1/32).

**Novo: globalni optimum za q ≥ 2 je izvan Codexovog intervala.**
- q* = 208^{1/6} ≈ 2.434131. Tamo je q³ = √(13·16) točno između prostih potencija 13 i 16 (prozori ≈ 2.43, 5.92, 14.42).
- sup r = log(16/13)/4 ≈ 0.0519. To je **3× više od 119^{1/5} i 5× više od φ²**.
- Sljedeći lokalni optimumi: 2.454 (0.0396), 2.414 (0.0395), 2.154 (0.0372), 2.736 (0.0334).
- Za q < 2 rezultat je trivijalan (prozori ne sadrže cijele brojeve), pa nije uzet u obzir.

**Lean (`PhiWindowsWideV1.lean`).** Datoteka je izvan clean-rh, jer guard zabranjuje pojmove „window” i „autocorrelation” (Weil/AEGIS korpus). Provjereno s `lean --trust=0` i leanchecker (exit 0), samo standardni aksiomi.
- `windows_free`: za q = 17/7 (racionalni omjer blizu q*), svaku prostu potenciju n i m ∈ {1,2,3} vrijedi 1/16 < |log n − m log(17/7)|. Dakle sva tri prozora su slobodna pri **r = 1/32**, dvostruko šire od 1/64, gdje φ² pada.
- Dokaz koristi samo log x < x − 1 i cjelobrojne nejednakosti. Iznimke 6, 14, 15 nisu proste potencije.

**Ograde.**
- Slobodni prozori su nužni, ali ne i dovoljni za izvornu „four-packet coercivity”. Ograda D128 > 17/10 ovisi o r i testnoj funkciji, i ovdje nije ponovo provjerena za q = 17/7.
- Ni φ² ni 208^{1/6} nemaju posebnu ulogu: optimum određuju razmaci među prostim potencijama, a ne zlatni rez.
- Ništa od ovoga nije RH.

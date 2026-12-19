# AEGIS · Predaja diskretnog aritmetičkog dokaza

**Status ovog commita · RH OPEN.** Ulaz su verzije iz `PINS.json`. Baza je `29d66c658a085b48c63eff21f489d12b32efb1f9` u forku Aegis-Omega/formal-conjectures. Ovo je samostalni radni presjek. Rezultati se ne prenose na HEAD PR-a #102.

## Provjereno lokalno

- Šest modula u roditeljskom direktoriju od `AegisDiscreteV1` do `AegisPlacesV1`. Kompajler `lean --trust=0 -DwarningAsError=true` i modularni `leanchecker` vraćaju 0. Dvije negativne kontrole su u `tests/`. Pojedinačne komande, SHA-256 i popis aksioma su u `CHECKED.log`.
- Vanjski ulazi pokrivaju tačno 199 modula. Svaki je kompajliran na Lean 4.33.1 i provjeren modularnim checkerom. Pinovani Mathlib se u ovom koraku koristi iz postojeće kompilacije. `PORTS.sha256.tsv` daje putanju, SHA-256 izvornog koda, lokalnog porta i izgrađenog objekta. `port.patch` sadrži naše izmjene kompatibilnosti u navedenim datotekama.
- Ulazi su iz rada Leventa Alpögea u čitljivoj preradi Anthropic, Apache 2.0, izvor i pin u `PINS.json`, licenca i atribucija u `upstream/`. Koristimo izbor kvadratnog karaktera, procjene prostih suma i postojanje aritmetičkih podataka. Izbor nezavisne familije slika prati njihovu konstrukciju. Nema uvoza završnog RH/GRH teorema ni njihove glavne nejednakosti.
- `AegisOmega.Discrete.Lift.rh_of_sparse` je **uslovna implikacija**. Provjera tačnog tipa namjerno je odbija s RC 1. Izlaz i stvarna Lean proba su u `NEGATIVE.log`.

## Šta tačno ostaje

Nakon `apply rh_of_sparse` pa `apply samples_of_nodes` Lean vraća

```lean
⊢ ∀ {P : New.Parameters} (D : New.Data P) (r : ℕ),
    D.natX = r ^ 4 + 1 → ↑D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB)
```

Jedina nova stvar koju ova ruta sada treba jeste ovaj račun za stvarni D. `frame_cost` zadržava nenegativnu cijenu neiskorištenog ranga do kraja poređenja. Spojiti ga s `New.Data.enough_forms`, `span_short_integralRamified_eq_top`, `indexLe_normalizedPoincare` i `integral_forms_long`. Te četiri vanjske geometrijske leme još nisu dio ovog presjeka. Potom treba provjeriti završnu deklaraciju, stvarno zatvorenje zavisnosti i aksiome. Ne treba tražiti znak svakog sabirka. Nema razloga ponavljati račun L138 ni ASTRA.

Na intervalima od r⁴ do (r+1)⁴ dovoljan je po jedan gornji uzorak uz istu konstantu za dovoljno veliko r. Teorem `tangent` iskorištava jednostranu zakrivljenost. Cijena interpolacije je najviše 216²·ν·√n. `wrong_sign` dokazuje da ispuštanje oduzimanja gustine ili zamjena plusom ruši svaku sublinearnu ogradu za svaki linearni pomak. `opposite_sides` pokazuje i lažni prolaz s C=0 pri pogrešnoj kalibraciji.

## Reprodukcija

Preuzeti samo arhivu čiji URL i SHA-256 daje `PINS.json`. U ovom direktoriju `python3 -I restore.py /path/to/upstream.tar.gz /path/to/empty-dir` lokalno provjerava i priprema samo navedene module. Dodavanje `--execute` pri prvom pokretanju radi punu skupu kompilaciju u praznom radnom direktoriju uz dostupan originalni Lean, leanchecker i izgrađene zavisnosti u .lake/packages. Za postojeće potvrđene ulaze koristiti logove.

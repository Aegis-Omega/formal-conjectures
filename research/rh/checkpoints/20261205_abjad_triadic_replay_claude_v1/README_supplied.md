# Prijenosivi Abjad replay

Paket sadrži RHAbjadSignedSchurAssemblyV1.lean, RHAbjadIndependentTriadicV1.lean
i svih 183 projektna Lean modula u njihovom zajedničkom zatvorenju uvoza.
LEAN_PATH treba samo pinovani Mathlib i njegove instalirane Lake pakete.
Raniji Abjad ZIP, projektni oleani i pristup /workspace nisu potrebni.

Pinovi

- formal-conjectures 0663bb96d81a59348246972ee519c86f25f34047
- Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
- Lean 4.33.1 819816b2e0a3bf405af45ae5c7af2491d8f5bee6

Pokreni iz raspakiranog direktorija, s apsolutnom putanjom do lokalnog
pinovanog Lake projekta za Mathlib:

    export LEAN_PATH="$(cd /putanja/do/pinovanog/aegis_rh_weil && lake env printenv LEAN_PATH)"
    python3 replay.py --jobs 2

Skripta provjerava hasheve, izrađuje projektne oleane u novom praznom
direktoriju uz lean --trust=0, ispisuje #print axioms iz oba završna
modula i pokreće leanchecker na njima. Opcionalni --out prima prazan
direktorij. Dokazni izvori u src/ su u putanjama njihovih Lean modula.

source-provenance.tsv daje SHA-256 i porijeklo svakog izvora.
Oznaka pr92-replay znači arhivirani PR #92 Lean replay iz
research/rh/checkpoints/20261110_independent_eleven_analytic_closure_v1,
čiji ZIP ima SHA-256
014879d4bc7dc3e114666a9eb05c91d2f3ae87ff992793bc002a0109eaec5d6f.
Novi arhiv ne sadrži Mathlib binaries.

Q16.16 plafon je 57 430 far jedinica. Dokazani trošak za n+1
nezavisnih atoma na zadanoj mreži je najviše 16 413 + n po redu.

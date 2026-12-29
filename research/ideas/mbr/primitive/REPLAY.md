# Nezavisni replay (Claude, 2026-12-06)

- `sha256sum -c SHA256SUMS`: svih 7 fajlova OK.
- `lean --trust=0 -o MbrPrimitive.olean MbrPrimitive.lean` (Lean 4.33.1): exit 0. Svih 5 teorema zavisi samo od `propext, Classical.choice, Quot.sound`.
- `leanchecker MbrPrimitive`: exit 0.
- Lokalno izgrađen `.olean` ima SHA-256 `f6fb2d9019c5762f1efa06f5b2e2cea9d0b37afad69af1d9543a6657c357e9ba`. To je **isti** hash kao izgubljeni udaljeni binarni fajl u `remote-receipt.json`, dakle reprodukcija je tačna do bajta.
- `python3 -I verify_spectral.py`: izlaz je JSON identičan `verify_spectral.json`, sa svih 6 egzaktnih testova PASS.
- `check_transfer.py` je vlastiti nezavisni kod. Rezultati:

| X | E_full/X² | E_res/X² | (π/2δ)²G_X / X² | nejednakost |
|---|---|---|---|---|
| 2^10 | 0.584 | 0.436 | 6.22 | drži |
| 2^12 | 0.419 | 0.360 | 4.45 | drži |

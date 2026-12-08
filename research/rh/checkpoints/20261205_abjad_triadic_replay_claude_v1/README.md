# Independent replay: triadic Abjad sign + join to PacketSchurFamily (2026-12-05)

**Independent local replay of a restricted packet class. Not RH. Window 13/8 not closed.**

- Archive: `AEGIS-Abjad-portable-replay.zip` (Google Drive), SHA-256
  `d7aa0786afd32c51ac5a6e226302abc891e899ff8a475cf6c65244a7680472fd`; `sha256sum -c SHA256SUMS`: OK.
- Pins: AEGIS / Formal Conjectures `0663bb96d81a59348246972ee519c86f25f34047`,
  Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- 183 project modules. 151 are byte-identical (git blob) to files on pin `c248029`; the 32 that are not
  are listed in `NOT_ON_PIN.txt`: 27 Hadamard / Li-criterion library modules and 5 Abjad modules
  (stored here under `candidate_sources/`). The import closure is exactly the 183 modules plus Mathlib/Lean core.
  None of the 32 contains `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`.
- Clean build from source (supplied oleans NOT used), every module `lean --trust=0 --threads=1`:

      python3 -I replay.py --jobs 2 --out <empty dir>      # LEAN_PATH = pinned Mathlib build

  Result: `lean RC=0` for 183/183; `leanchecker RC=0` for `RHAbjadSignedSchurAssemblyV1` and
  `RHAbjadIndependentTriadicV1` (`logs/replay-183.log`). All six axiom reports: `[propext, Classical.choice, Quot.sound]`.

## What is proved (unconditional)

`independent_triadic_coercive` (any `n`): for atoms `gs : Fin (n+1) → WeilCompactSmoothGV1` with moment conditions,
`HalfWidthAt (gs i) r (center i)`, `0 < r ≤ 1/256`, `2r ≤ 1/(2·3^(4n))`, and centres
`center j − center i = 4·dist(i,j)·log 3`:

    Re B(Σ gs, Σ gs) ≤ −(5671/3200 − 2·16413/65536) · Σ energy(gs i)      (≈ −1.271 · Σ energy)

Real row sum `Σ_j pairCost(dist i j) ≤ 16413/65536` for every `n`. The 5671/3200 diagonal is discharged
internally (`fine_diagonal_5671_over_3200_v3`). `independent_triadic_q16_coercive` is the Q16.16 instance:
ceiling rounding adds one unit per pair (`16413 + n` units), so only that instance needs `n ≤ 41017`
(bound `−(641/32768)·Σ energy`). **Correction to the first version of this README:** 41018 atoms is a cap of
the Q16 instance only, not of the result.

## Join (`RHAbjadTriadicCofinalJoinV1.lean.src`, written in this replay)

SHA-256 `9a9e11534f7a5f05f5621b32c38a89ebc13be0aa1377bf4bdc210da2a4d4af75`. Compiled against the 183 fresh oleans:
`lean --trust=0 -DwarningAsError=true` rc=0, `leanchecker` rc=0 (`logs/join-*.log`).

    triadic_packet_sign                        : 0 ≤ −Re B(g, g)
    triadic_packet_schur_family                : PacketSchurFamily g
    triadic_packet_cofinal_certificate         : cofinal lower certificate (cofinal_certificate_of_packet_schur)
    triadic_packet_zero_quadratic_nonnegative  : 0 ≤ Re Σ_ρ (canonical zero quadratic of g)

for any `n`, built on `independent_triadic_coercive`, with `g = packetSum (fun _ => 1) gs` (moments of `g` from `nine_moment_packetSum`).
All four: `[propext, Classical.choice, Quot.sound]`.

## Scope

- This is the Weil sign for the triadic class only. `PacketSchurFamily g` for a single `g` is equivalent
  to the sign of that `g` (`packet_schur_of_zero_nonnegative`), so the join adds no strength beyond the sign.
- RH needs the sign for every moment-zero compact smooth `g`. Arbitrary `g` is not a sum of
  exponentially narrow atoms (`2r ≤ 1/(2·3^(4n))`) on consecutive `4·log 3` lattice points; the atom count
  is not the obstruction, the class shape is.
  No producer of `UniversalActualResonanceRowCertificate` / `EveryPacketCofinalLowerCertificate` exists here.
- `CentreIntervals` (13/8 window) is unaffected and open.

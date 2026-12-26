# Independent replay of the abstract Gaussian mesh lemma (2026-12-05)

**Independent local replay of an abstract lemma. Not RH. No unconditional mesh bound.**

- Archive: `RHGaussianMeshBoundV1-replay.zip` (Google Drive), SHA-256
  `8503d595967cd0582258d1b092e61828ebbe30f59d30b9a1d1351ee3a8a76837`; `sha256sum -c SHA256SUMS`: all OK.
- Source `RHGaussianMeshBoundV1.lean` (stored here as `.lean.src`), SHA-256 `60131344ca0a3458c4bd501f479d1b6479f13da074300db30cdfd04791b14a8c`.
- Pins: AEGIS / Formal Conjectures `0663bb96d81a59348246972ee519c86f25f34047`,
  Lean 4.33.1 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
  Imports: Mathlib only (five modules, `IMPORTS.txt`); no `sorry`, no `axiom` in the source.
- Command (from the unpacked directory, `LEAN_PATH` = existing Mathlib `0df444a` build, no `lake build`):

      bash replay.sh --use-lean-path

- Result: `lean --trust=0 exit=0`, `leanchecker exit=0` (`logs/`). The eight axiom reports:

    'AEGIS.RHGaussianMeshBoundV1.density_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AEGIS.RHGaussianMeshBoundV1.band_lower_of_pointwise_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AEGIS.RHGaussianMeshBoundV1.mesh_centers_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AEGIS.RHGaussianMeshBoundV1.mesh_lower_of_orbit_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AEGIS.RHGaussianMeshBoundV1.mesh_lower_of_orbit_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AEGIS.RHGaussianMeshBoundV1.spectral_orbit_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AEGIS.RHGaussianMeshBoundV1.gaussian_rate_nonpos_on_critical_line' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AEGIS.RHGaussianMeshBoundV1.mesh_lower_of_spectral_bounded_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]

## Scope

`mesh_lower_of_spectral_bounded_remainder`: for abstract `P`, `K s = ∑' c_i exp(e_i s)` with
`∑ ‖c_i‖ < ∞`, `Re e_i ≤ 0`, and `|P s + Re K s| ≤ D` for large `s`, every mesh eventually has
`band P ≥ −(D + ∑ ‖c_i‖)`, one constant for all meshes. `mesh_lower_of_orbit_norm`: an eventually
bounded orbit norm gives a uniform eventual lower bound for `band (Re O)`.

- `detectingPacket`: the pinned `RHExistingProofFusionV1.rh_iff_prime_only_orbit_eventually_bounded`
  gives the eventual orbit bound under RH, so `mesh_lower_of_orbit_norm` applies once the concrete
  Gaussian weight is identified with `band`/`density` (and integrability is shown) — no spectral
  expansion needed. That identification is NOT in this module.
- `realDetectingPacket`: needs its own orbit bound or a proved link between the two orbits.
- The unconditional mesh bound remains open.
`SHA256SUMS.supplied` is the archive's own list (its `reference/` copies of the Mathlib imports are not stored here).

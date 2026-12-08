
# MBR §8.17: centered detector and reverse dyadic transfer

2026-12-08, replay input HEAD `496122e41c98737f0f9fec5966da70617ff56d11`, PR #102. Integration parent `0b4a2507283cf65d8d859690530d41330b2c4687`: both imported Git blobs rechecked unchanged, and newly added §8.16 (Báez-Duarte periodic tail) preserved. This is a deterministic reduction, not a proof of RH.

For W_X = [X,2X) ∩ ℕ and V_X(f)=Σ_{n∈W_X}(f(n)-mean_{W_X}f)², define Rf(n)=f(n)-2f(⌊n/2⌋). Then:

1. `fullDetector_variance_eq`: V_X(fullDetector_N)=4 V_X(Rψ), for N≥2X. The entire cutoff-dependent constant Σ_{d≤N} μ(d)log d is eliminated exactly. `dyadicResidual_chebError`: Rψ=R(ψ−id)+(n mod 2).
2. `energy_decompose`: least-squares centering is the exact minimum over constant shifts. `window_pair_pullback` and `dyadic_difference_energy`: each integer is duplicated by n↦⌊n/2⌋ on W_{2X}, with factor 8 in squared energy. Thus `dyadic_variance_root_le`: √V_X(f)≤[√V_{2X}(f)+√V_{2X}(Rf)]/√8. The uncentered analogue is also proved.
3. `dyadic_variance_inverse`: write A_j=√V_{2^j X}(f)/(√8)^j and B_j similarly for Rf. A_j≤A_{j+1}+B_{j+1}; if B_{j+1}≤C r^j with 0≤r<1, C≥0 and A_j→0, then √V_X(f)≤C/(1−r). The terminal condition is explicit, not silently dropped.
4. `dyadic_mean_gap_sq_le`: bridge W_{3Y} overlaps W_{2Y},W_{4Y}; Y(mean_{W_{2Y}} f−mean_{W_{4Y}} f)²≤4V_{2Y}+8V_{3Y}+4V_{4Y}. This controls independent local centering constants. `variance_sub_le` controls a perturbation by its uncentered L2 norm.

## Independent replay
Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Inputs Git blobs VortexMobiusResonanceV1.lean 1a0b206a95bac7a7f7b7495499fb7457488da008 and MbrChebyshev.lean 4e6af55c55c83509faf89b2aeb55d85106f707ba. Both compiled in the sandbox; same blobs at integration parent. Sandbox mbr-centered-residual-20261208, session sbx_r0Kq1JoVgkaf3z4HfgL6AYsrAFfQ, source snapshot snap_J6g1hHmIj2jH5A20HQjxEg4sE1Kt, timeout 2700000 ms, deny-all.

| Module | Git blob | SHA256 .lean | SHA256 .olean | SHA256 Lean log |
|---|---|---|---|---|
| MbrCenteredResidual | e456d9816ab07b4502fc608c5dda781a64933b69 | bdec6a51f0d6624bdd631f685daa5e69e874e16961cc129a95d14bd7ba60cf1d | 8cd8bf7050823a2f69e5d72e25944430aa109f96d22d0bc670ea1e539dd44ccb | 1c4658bc0c7e15fff077e6464618ece4d37eea62a517b9a96433e89c7ae28e3c |
| MbrCenteredTransfer | 273105b0205a699924b3c001018b6099da102537 | 90894c2f1ec5d5d83f1d9141e96d9fefdd7deb0732c71287b9e187fa815e4fe2 | e71cbc13bf70ca1e3d98bfa3d4cd10605012a41f123018271ca984d16e02e00b | 9fd11fe9acbca01624f553bd7897ca27fa8eead8bc0b86b414cfca1edc50f771 |

Commands cmd_dd7c790beca84e3db7f085e19a97 and cmd_3da066440c464a39bb80ad046858 each returned LEAN_EXIT=0 and CHECKER_EXIT=0. Both checker logs SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855. Audit of 10 + 5 printed theorems: exact standard axiom set [propext, Classical.choice, Quot.sound], no sorryAx. Earlier failed replay corrected unfolding energy, real geometric sum formula, and power normalization; final source statements unchanged. Export via 1200-byte chunks verified identical Git blob SHA.

```sh
cd research/ideas/mbr
export LEAN_PATH="$PWD:$LEAN_PATH"
set -e
for m in VortexMobiusResonanceV1 MbrChebyshev MbrCenteredResidual MbrCenteredTransfer; do
  lean --threads=1 --trust=0 -o "$m.olean" "$m.lean"
done
leanchecker MbrCenteredResidual
leanchecker MbrCenteredTransfer
```

## Next real mathematical target
The constant-free residual is a distinct candidate for a sufficient condition, not an unconditional improvement of the arithmetic bound. For f=ψ−id, PNT f(n)=o(n) should supply terminal A_j→0 (paper inference; not yet formalized here). A bound V_X(Rψ)≪X^(2+ε), via the parity perturbation and reverse transfer, would bound V_X(f) at the corresponding scale. Overlapping means then allow chaining; the unknown global mean mode must be controlled separately (do not infer pointwise error from variance). Formalize the terminal and overlapping mean transfer and test the arithmetic variance bound itself, not the already circular Vaughan decomposition. Type II, G_X, Báez-Duarte convergence and independent AEGIS RH remain OPEN.

## 2026-12-08: terminal from sublinear growth (LEAN)

`MbrCenteredTerminal.lean` adds four audited theorems: `rootVar_uniform`, `sqrt_height_scale`, `reverseScale_tendsto_zero_of_sublinear`, `dyadic_variance_inverse_of_sublinear`. For every positive integer X and any real sequence f with ∀η>0, ∃N, ∀n≥N, |f(n)|≤η n, the terminal A_j=√V_{2^j X}(f)/(√8)^j tends to zero. Hence the geometric inverse estimate no longer needs a separately assumed terminal limit. The residual bound B_{j+1}≤C r^j is still explicit. Specialization of sublinearity to ψ−id via a formal PNT import is not yet done.

Replay in same 45-minute Vercel session, command cmd_1f6251ccb7b545f78f0170e22e7b: LEAN_EXIT=0, CHECKER_EXIT=0. All four printed theorems use only [propext, Classical.choice, Quot.sound]. Git blob 43f4dbea258cef1ee84767b4a79d98064993ad26, verified identical to exported source. Source SHA256 d95cc38ffc14feb1b0485bd39efa96ffb36c0e93c072dd7c1e8a8fff46b7fbf0; .olean SHA256 9d4e56971adbfa10b5c2feadd3c44a60c81e1325ab2db3c2e3b561cdc0ceb50f; Lean log SHA256 86bb6bb9e5074f3aef7bf2fa126d721ac2d57dec08f5fa372e9ce032c351ff49; empty checker log SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855.

```sh
lean --threads=1 --trust=0 -o MbrCenteredTerminal.olean MbrCenteredTerminal.lean
leanchecker MbrCenteredTerminal
```

Remaining: bind sublinearity to ψ−id, quantitative residual-to-variance and overlap-to-global-mean transfer, and actual arithmetic residual estimate. No RH claim.

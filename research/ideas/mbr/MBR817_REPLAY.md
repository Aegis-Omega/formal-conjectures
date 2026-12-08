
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

## Quantitative inverse and mean recovery (2026-12-08)

Replay parent `acf1e99f0d0a02f7547f26c0462bf3f048f5ddfa`. Earlier centered modules unchanged (Git blob IDs e456d9816ab07b4502fc608c5dda781a64933b69, 273105b0205a699924b3c001018b6099da102537, 43f4dbea258cef1ee84767b4a79d98064993ad26).

For a<3/2 define q=2^a/√8<1. `rootVar_of_residual_power` proves √V_X(f)≤[Cq/(1−q)]X^a from f=o(n) and √V_Y(Rf)≤CY^a for Y≥X. For f=ψ−id the parity correction has energy ≤Y, so a≥1/2 gives D=(C+1)q/(1−q) under the explicit bound √V_Y(Rψ)≤CY^a.

For a>1/2 and all Y>0, √V_Y(f)≤DY^a implies the adjacent dyadic mean gap is ≤K Y^(a−1/2) between W_{2Y} and W_{4Y}, with K=4D·4^a. Define L=|mean_{W_2}f|+K/(2^(a−1/2)−1). `dyadic_mean_power` yields |mean_{W_X} f|≤L X^(a−1/2) for X=2^(j+1); `dyadic_energy_power` yields E_X(f)≤(D²+L²)X^(2a). `chebError_dyadic_energy_of_centered_residual` composes these for ψ−id. No unknown global mean hypothesis remains. All estimates are conditional on the stated residual bound; sublinearity remains explicit until a PNT instance is bound.

| Module | Git blob | SHA256 .lean | SHA256 .olean | SHA256 Lean log |
|---|---|---|---|---|
| MbrCenteredPower | 73b84fb2acc0bd649a2c93aaf558349f4e5663eb | ba16deb339400bf3bfaa4787cc4576a58e293b3af82d0faf389f8fd0c542229f | 2a29a851ae4a23e64b600dbb1abf505ff4cf5b90765bfee1deef491e04f6ddfa | 7bc2140788f0f149ccee89436194d3b09635d5001ab2d519c76fc4e44a695e2b |
| MbrCenteredMean | 1ad45a82a94213d5c5ef1fe850a4bcf8fcf7829e | 97d3b6ed59d12dae609ddf90c1cff19f6c5a3f028ab28106af8a7e4e2befc7fc | 671e507c6c510348fd6a0e5c743a28e094c61056ebeb9dabaef62259af586c37 | e487f75723289b1b02f98ab8c73303dd90ba0bac21586f50ccacb7a625ee15cc |

Vercel session sbx_r0Kq1JoVgkaf3z4HfgL6AYsrAFfQ, commands cmd_dde30b1fe64b4052ae5b18cd67fd and cmd_c7f6d6b1100e4999b47af104386f. Both LEAN_EXIT=0 and CHECKER_EXIT=0; both checker logs empty, SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855. 7 + 5 axiom reports, each exactly [propext, Classical.choice, Quot.sound]; no sorryAx. First Mean replay corrected an ordered-power lemma and a rewrite of a product of squared terms; statements unchanged. Verified Git blob equality after chunked export. Linter warnings only.

```sh
# after the previous modules, in the same pinned lake env
for m in MbrCenteredPower MbrCenteredMean; do
  lean --threads=1 --trust=0 -o "$m.olean" "$m.lean"
  leanchecker "$m"
done
```

Next: bind PNT to sublinearity if a proved compatible source is available; formalize passage from dyadic L² energy to summability of |ψ(n)−n| n^(−σ−1) for σ>a−1/2, then analytic continuation / zero-free consequence only with a verified analytic bridge. The actual centered arithmetic estimate √V_X(Rψ)≪_ε X^(1+ε) is OPEN. These results do not establish it and do not prove RH.

## Discrete absolute Mellin criterion (2026-12-08)

`MbrCenteredMellin.lean`, parent `6349386d60f9daf504416bb358b843e2bfe37cff`. Define mellinTerm(f,σ,n)=|f(n)| n^(−σ−1) for n≥2 and zero otherwise. Given a>1/2 and dyadic E_X(f)≤B² X^(2a), Cauchy–Schwarz gives Σ_{X≤n<2X} mellinTerm≤B X^(a−σ−1/2) for σ+1≥0. For σ>a−1/2 the dyadic sums form a convergent geometric majorant. `sum_dyadic_blocks` gives the exact finite partition; `summable_mellinTerm_of_dyadic_energy` proves actual Summable. The composition `chebError_mellin_summable_of_centered_residual` gives the criterion for f=ψ−id under the same explicit sublinearity and centered residual bound as above.

Git blob 74e14f2c7482073ae827f530d20bc717f80b88ae; .lean SHA256 2d007329d56a6b46675cb56b5d2e5e4f4ddea9cb735db746d839a1791a4c7767; .olean SHA256 239849dc0320e07f88c27b08a9beadc813823a08e100cef2d2ef1567e861815f; Lean log SHA256 c534432d23f386bbb410981eae0cdedbee048333e6405d6d50aa889daa3d6338; checker log SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855. Session sbx_r0Kq1JoVgkaf3z4HfgL6AYsrAFfQ, cmd_e457159250734e29a03ec0d45273: LEAN_EXIT=0, CHECKER_EXIT=0. Four axiom reports exactly [propext, Classical.choice, Quot.sound]; no sorryAx. Source blob matched after chunked export.

```sh
lean --threads=1 --trust=0 -o MbrCenteredMellin.olean MbrCenteredMellin.lean
leanchecker MbrCenteredMellin
```

OPEN: actual centered arithmetic bound for all ε>0 (a=1+ε<3/2), compatible PNT source binding, and analytic bridge from the discrete absolute Mellin convergence to holomorphic continuation of the logarithmic derivative with pole term removed. Do not infer a zero-free half-plane or RH before those obligations are proved. The Mellin criterion is conditional and no new arithmetic cancellation was established.

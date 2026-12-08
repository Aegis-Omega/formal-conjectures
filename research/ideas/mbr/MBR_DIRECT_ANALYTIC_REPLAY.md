

**Ispravka statusa 2026-12-08 — koristiti postojeći VRDP dokaz prije novog rada.** Na pinu `f308f88c69f36c42e2aab4eb7c8cc79a04cd6c13`, `vrdp/VortexDilationV1.lean` (blob `5726d94b4969a01c495c8855086bcbdb60513ef2`) već sadrži `LSeries_dil` (164), `LSeries_defect` (178), `LSeries_b` (205), `factor_ne_zero` (211), `summable_b` (235), `strip_zero_free` (250), `halfplane_minus_one` (322), `zeta_zero_free_of_mode` (389) i `vrdp_obstruction` (457). `abjad_vortex/VortexGRHV1.lean` već sadrži `F_eq_LSeries` (59) za parcijalne sume s točkastom Big-O hipotezom. `vrdp/REZULTATI.md` §1 bilježi prethodni replay, a §2 već opisuje L²→Mellin→zero-free redukciju (papir; točkasta varijanta LEAN). Prethodne ChatGPT oznake da beskonačni Dirichletov identitet i analitički zero-free argument ne postoje su netačne. Novi MBR moduli pružaju specifičnu L²/Abel formalizaciju, ali ne novu aritmetičku uštedu; njihovi replay zapisi ostaju valjani. Ako je potreban spoj nove L² formulacije na stari VRDP, koristiti postojeće deklaracije i provjeriti tačne hipoteze, ne dokazivati ih ponovo. Bezuslovna rezidualna ograda RH-snage nije potvrđena ovim pregledom; ne označavati je dokazanom niti tvrditi RH. Nije izvršen novi kernel replay u ovoj ispravci.

# MBR §8.18: direct residual Abel transform

2026-12-08. Replay pin `a7bd5ba415a2862fde841e48536818fe833de9ab`; integration parent `a7bd5ba415a2862fde841e48536818fe833de9ab`. All eight transitive local source blobs rechecked against replay inputs.

## Kernel-checked result

Let Rψ(n)=ψ(n)−2ψ(⌊n/2⌋), V_X the centered window energy on [X,2X), and suppose √V_X(Rψ)≤C X^a for all natural X>0, with C≥0, a>1/2. For σ>a−1/2, the existing mean recovery and dyadic summability are applied **to Rψ itself**. This yields Σ_{n≥2}|Rψ(n)| n^(−σ−1)<∞ directly. No PNT, sublinearity, backward inverse or Chebyshev-error hypothesis is required for this route.

Define F(s)=Σ_{n≥2}Rψ(n)[n^(−s)−(n+1)^(−s)]. For Re s≥σ>0 and |s|≤M, the mean-value bound is |n^(−s)−(n+1)^(−s)|≤M n^(−σ−1). Summable uniform majorization on bounded open subdomains gives differentiability on Re s>σ. The composed theorem is `residual_abel_holomorphic` in `MbrResidualAnalytic.lean`.

## Remaining analytic binding (PAPER; not Lean)

For Re s>1, put b(n)=Λ(n)−2·1_{2|n}Λ(n/2), so Σ_{k≤n}b(k)=Rψ(n), Rψ(1)=0. Finite Abel summation:
Σ_{n≤N} Rψ(n)(n^(−s)−(n+1)^(−s)) = Σ_{n≤N}b(n)n^(−s) − Rψ(N)(N+1)^(−s).
The elementary Λ(n)≤log n bound gives Rψ(N)=O(N log N), hence the terminal tends to zero for Re s>1. Absolute convergence and dilation of the Λ Dirichlet series yield
F(s)=(1−2^(1−s))(−ζ'(s)/ζ(s)).
This is a paper derivation using standard properties, not yet a checked Lean theorem. Mathlib has `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` and `riemannZeta_ne_zero_of_one_le_re`; bind the exact finite Abel identity and limit to those lemmas.

If σ<1, the identity theorem on the connected domain {Re s>σ} minus {1} extends ζ F+(1−2^(1−s))ζ'=0 there. The multiplier has zeros only on Re s=1, so an isolated zero of ζ of multiplicity m≥1 with σ<Re s<1 is impossible: ζF vanishes to order at least m, while the second term has order exactly m−1. Together with the known nonvanishing for Re s≥1 and functional symmetry, a centered bound V_X(Rψ)=O_ε(X^(2+ε)) for every ε>0 would therefore imply RH. This conclusion is conditional PAPER, not a Lean proof. In particular the actual arithmetic bound remains OPEN; this does not claim new cancellation or a zero-free region.

## Replay

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Snapshot snap_J6g1hHmIj2jH5A20HQjxEg4sE1Kt; earlier session expired (410) during correction. New session sbx_pGgOJw5S19iJ6Og5zKdtqFJrLxf4, 45-minute timeout, deny-all. All eight dependency sources were fetched from the pin and verified by Git blob before recompilation (command cmd_ffd7b73930624bcba616544df013). Final command cmd_d87097476deb4e2c930df01d16e7 directly returned LEAN_EXIT=0, CHECKER_EXIT=0 and six standard-axiom reports.

| Evidence | Identity |
|---|---|
| Git blob | 0e49eae2d7c0f172318842dedc81657ca2d14ba8 |
| .lean SHA256 | c0708e22945aa78c7098836617ba8eddd2d6eeeb500e92dd9189593a59333311 |
| .olean SHA256 | f57ad65f3690813a77f2834b46006f704a374aeed697fd8267f76da65ddbd790 |
| Lean log SHA256 | b1a2cc2a320e3c8c82c8276589f8f69569ffa6ccb770674c2189cb8a8bfbcc9a |
| Checker log SHA256 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 |

Six printed declarations each depend only on propext, Classical.choice, Quot.sound; no sorryAx. Syntax, const_cpow argument and pointwise function equality corrected after unsuccessful attempts. Exact blob equality verified after chunked export.

```sh
# after previous MbrCenteredMellin replay, within pinned lake env:
lean --threads=1 --trust=0 -o MbrResidualAnalytic.olean MbrResidualAnalytic.lean
leanchecker MbrResidualAnalytic
```

Next: finite Abel identity, dilated von Mangoldt L-series and zero-order argument in Lean; focus actual arithmetic work on centered Rψ rather than another PNT binding. RH OPEN.

## Exact finite Abel identity and dilation (2026-12-08)

`MbrResidualAbelIdentity.lean` establishes the finite arithmetic binding, including the terminal. For b(n)=Λ(n)−2·1_{2|n}Λ(n/2), its prefix through N is Rψ(N). In Lean:
- `finite_abel_complex`: general finite Abel summation.
- `finite_evenDilation`: exact even-index reindexing by n↦n/2, including zero.
- `psi_prefixC`, `residualCoeff_prefix`: exact arithmetic prefix identities.
- `residual_abel_finite`: Σ_{n≤N} abelTerm(Rψ,n,s)=Σ_{n≤N}b(n)n^(−s)−Rψ(N)(N+1)^(−s).
- `finite_vm_dilation`, `residual_dirichlet_finite`: the latter sum equals Σ_{n≤N}Λ(n)n^(−s)−2^(1−s)Σ_{k≤⌊N/2⌋}Λ(k)k^(−s).

All statements hold for arbitrary complex s and natural N (the n=0 coefficients vanish). This is the exact finite bridge; passing to infinity and the identity theorem still need verification.

Git blob c87e32e1099f88a0c704d017b5cb2ea74a6fe916; .lean SHA256 d72f36ab6af1209f1dfde007030a147cfef63f43f635d95ce2d01d6e9cb53d75; .olean SHA256 63e35101b1438ff64bfb8bf5c85be237bed14952652427fd6a726a6c02235452; Lean log SHA256 93102e753f67ecfda8eaf654909498148be1a9ca4be1b3e6691384605b6a44f2; checker log SHA256 e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855. Session sbx_pGgOJw5S19iJ6Og5zKdtqFJrLxf4, command cmd_c76ce5909daa404aa3b86e6e88de. LEAN_EXIT=0 and CHECKER_EXIT=0; all seven axiom reports exactly [propext, Classical.choice, Quot.sound]. No sorryAx. Earlier attempts fixed explicit range-sum rewrites and cpow exponent normalization; final statements unchanged. Exported source Git blob verified identical.

```sh
lean --threads=1 --trust=0 -o MbrResidualAbelIdentity.olean MbrResidualAbelIdentity.lean
leanchecker MbrResidualAbelIdentity
```

Next: prove vanishing terminal in Re(s)>1 using elementary Λ≤log, use Mathlib summable von Mangoldt LSeries, pass to limit and bind logarithmic derivative. Arithmetic variance bound remains OPEN.

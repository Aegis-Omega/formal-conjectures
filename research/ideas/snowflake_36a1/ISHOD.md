# ISHOD — EKVIVALENT

The Snowflake trace-zero split is exactly the mod-9 vortex parity and the standard CM splitting criterion for `Q(√−3)`. Lean proves the equivalence for every good prime. The stronger interpretation that a vortex residue determines the trace has a counterexample inside one residue class modulo 36.

## Exact results

- Model `E: y² = x³ + 1`, Cremona `36a1`, LMFDB `36.a4`, conductor 36 and CM discriminant −3. For good primes, `a_p = p − N_aff`. The projective model adds the single point at infinity, so this is also `p + 1 − #E(F_p)`. The affine arithmetic at 2 and 3 is computed separately in the table. PARI obtains local bad-prime coefficients 0 at both primes. [LMFDB curve](https://www.lmfdb.org/EllipticCurve/Q/36/a/4)
- The archived Hasse module proves `(N_aff − p)² ≤ 4p`. For a cubic character χ at split primes, the Frobenius trace is `−(J(χ,χ₂) + conj(J(χ,χ₂)))`. The archived identity for `N_aff − p` uses the opposite sign.
- `affineCount_mod_three_of_split` proves `N_aff ≡ 2 (mod 3)` when `p ≡ 1 (mod 3)`. Of the fibres of the projection to y, those over y = ±1 have one point each. Every other fibre has 0 or 3 points. Thus `a_p ≡ 2 (mod 3)` at split primes, so the trace is nonzero.
- `affineTrace_vortex_iff` proves that, in the zero-based cycle `(1, 2, 4, 8, 7, 5)` modulo 9, the trace is zero exactly at positions 1, 3 and 5. Cubing is bijective in those classes and the affine count is p.
- `SnowflakeTraceTable.lean` checks all 25 primes below 100. It checks the finite CM norm rule for every split prime below 200. Its concrete counterexample is `7 ≡ 43 (mod 36)` with traces `−4` and `8`.
- Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The original source hash is `44b2ca0df86a8a90ce0eedd0cc04b790476a63e4e005fde45cadbedb0ca47a5e`. [Replay log](lean-replay.log)

## Hecke explanation

Let `K = Q(√−3)` and `f = (2√−3)`, of norm 12. The class number is one. Reduction of the six units gives all six units of `O_K/f`, by CRT for (2) and (√−3). Therefore an ideal prime to f has a unique generator α congruent to 1 modulo f. The assignment `ψ(a) = α` is a Hecke character of infinity type 1. Both local factors of the conductor are necessary. Modulo (2) alone the unit −1 is invisible, and modulo (√−3) alone the cube roots of unity are invisible.

For an odd split prime use `α = a + b√−3`. An element congruent to 1 modulo 2 is in this sublattice. The conditions are `p = a² + 3b²` and `a ≡ 1 (mod 3)`, with `a + b` odd following from p odd. The conjugate pair contributes `2a`. For rational integers prime to 6, `ψ((n))/n = χ_{−3}(n)`, so the CM theta series has weight 2, trivial nebentypus and level `3·12 = 36`. The unique normalized newform at this weight and level corresponds to E by modularity. This gives the standard (L(E,s)=L(s,ψ)) explanation. The global analytic identity uses the classical Hecke theta-series theorem and modularity. The Lean certificate establishes the trace-zero equivalence and the finite norm rule. [Number field](https://www.lmfdb.org/NumberField/2.0.3.1) · [Weight-2 newform](https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/36/2/a/a/)

## Reproducible computations

- `traces.py` compares an integer-only enumeration of (a^2+3b^2) to PARI 2.15.2 `ellap` for all **78,498** primes at most (10^6). There were no mismatches. The LMFDB class API supplies the first 25 prime coefficients, and all 25 match. The public q-expansion download returned coefficients through index 10,000 when asked for one million. All 1,229 prime coefficients in that file match, through 9,973. The comparison beyond 9,973 uses PARI. See `ap.csv.gz`, `lmfdb-qexp.txt` and `traces.log`.
- The histogram is over **39,231 split primes**. For the outermost bins ([-1,-0.8)) and ([0.8,1]), the observed counts are **7,981** and **8,074**. The CM arcsine model predicts about **8,036** in each. The semicircle model predicts about **2,042**. All ten bins are in `traces.log`. The coefficients are exact integers and the bin values use Python binary64.
- For (L(E,s+1/2)), PARI found **46** distinct ordinates in (0<t<50) on (Re s=1/2), with a Hardy-function sign change at each. In classical coordinates the completed function has sampled winding **46** on the rectangle with real edges 0 and 2 and heights 0 and 50. The meshes are (1/2,1/4,1/8), with maximum successive phase changes about (2.006,1.004,0.502) radians. The first two runs use PARI precision 77 significant digits and the refined run 96. This is a numerical argument-principle count. It has no interval bounds on the contour between samples. See `numerical.log`.
- The control is (L(E,w)C(w-1)) with (C(z)=101/50-2^z-2^{-z}). The even entire factor preserves the completed functional equation with the same conductor, gamma factor and root number. Along the far right real axis the product diverges, ruling out a normalized Dirichlet-series Euler product there. The control intentionally adds a known zero at normalized coordinate (1/2+(operatorname{arcosh}(101/100)+2pi i)/log 2), approximately (0.7038582475+9.0647202837i). This follows by substitution in (C), independent of numerical root finding. The actual completed (L)-value has sampled absolute value (8.20×10^{-6}) there. Any argument from the functional equation alone has the same input for this control.

## Za Claudea: veza s mod 9/36

The common object detected by the vortex is the quadratic splitting character (chi_{-3}). The degree-one Hecke character of conductor ideal ((2sqrt{-3})) supplies the missing angle. In particular, the cubic character in the finite-field Jacobi sum lives on (mathbb F_p^	imes) and depends on p. It cannot be identified with a fixed cubic Dirichlet character modulo 9 by matching the trace-zero classes. The mod-36 pair (7,43) is a direct test of that distinction.

On the Dirichlet side, compose infinitude in each vortex class with `affineTrace_vortex_iff` and then test separately whether the cubic character modulo 9 constrains a *distribution* of normalized Hecke traces within split classes. That question needs joint prime averages with the Hecke character. The computed splitting identity alone gives no zero-location theorem.

## Replay

From this directory, set `LEAN_PATH` to the compiled Mathlib pin and its package dependencies.

```bash
sha256sum -c SHA256SUMS
./replay.sh
python3 traces.py --lmfdb lmfdb-class.json --lmfdb-qexp lmfdb-qexp.txt
gp -fq numerical.gp
```

The two LMFDB snapshots came from the `ec_curvedata` query for `lmfdb_label=36.a4` and the `ec_classdata` query for `lmfdb_iso=36.a`. [Curve API](https://www.lmfdb.org/api/ec_curvedata/?lmfdb_label=36.a4&_format=json) · [Class API](https://www.lmfdb.org/api/ec_classdata/?lmfdb_iso=36.a&_format=json) · [Q-expansion download](https://www.lmfdb.org/EllipticCurve/Q/download_qexp/36.a4/1000000)

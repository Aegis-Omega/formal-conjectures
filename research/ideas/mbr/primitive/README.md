# MBR: primitive frequencies and Gallagher residual

Baseline: Aegis-Omega/formal-conjectures PR #102, HEAD
`585009115ff8265861fd7601b5ef915a77c45ab6`, `research/ideas/mbr/REZULTATI.md` sections 8.9--8.12.

Status: five auxiliary lemmas independently kernel-replayed on Lean 4.33.1 / Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The analytic reduction below is a paper proof, not a Lean certificate. No RH proof or new zero-free region is claimed.

## 1. Exact grouping

Let `D >= 1`, `D <= C X`, `w_d` be any complex weights supported on integers `D < d <= 2D`, and `|w_d| <= A`. For real `t`, set `r_d(t)=(-1)^floor(t/d)` and `T(t)=sum_d w_d r_d(t)`. This function is constant on `[n,n+1)` for integer n; hence its integral energy on `[X,2X)` equals the discrete energy for integer X. Values at the jumps do not matter in the integral. Do not sample the Fourier series at its jumps.

In local L2 (all the square waves have a common integral period), the square wave has Fourier coefficients `2/(pi*i*h)` for nonzero odd h, and zero otherwise. Group using `g=gcd(|h|,d)`, `h=g a`, `d=g q`. Both g and a are odd, with `gcd(|a|,q)=1`. The primitive frequencies are unique:

```
B_q = sum_{g odd, D < g q <= 2D} w_{g q}/g
T(t) = (2/(pi*i)) sum_{1 <= q <= 2D} B_q
       sum_{a nonzero odd, gcd(|a|,q)=1} exp(2*pi*i*a*t/(2*q))/a.
```

By `dyadic_g_bounds` and `dyadic_reciprocal_mass`, `sum_{D<gq<=2D}1/g <= 1`. Thus `|B_q| <= A`. The Lean `dyadic_group_bound` covers real weights (the complex extension follows by the triangle inequality).

For distinct primitive frequencies `a/(2q)` and `b/(2r)`, the nonzero integer determinant gives separation at least `1/(2 q r)`; on `Q<q,r<=2Q`, this is at least `1/(8Q^2)`. Both separation statements are in Lean.

## 2. Two unconditional sectors

For each dyadic denominator range `Q<q<=2Q`, the continuous separated-frequency large sieve (Montgomery--Vaughan Hilbert inequality) gives

```
Integral_X^{2X} |sum c_lambda exp(2*pi*i*lambda*t)|^2 dt
 <= C (X+Q^2) sum |c_lambda|^2.
```

This applies first to finite harmonic truncations and then to their L2 limits. The coefficient square mass for `|a|>H>=1` is `O(A^2 Q/H)` by the convergent sum of `1/a^2`. For all nonzero a the mass is `O(A^2 Q)`.

* Small primitive denominators `q <= floor(X^(2/3))`: apply the sieve directly with separation at least `1/(2 floor(X^(2/3))^2)`. Energy `O(A^2 X^2)`.
* Larger denominators: put `Q0=floor(X^(2/3))`, then `Q=2^j Q0`, `H_Q=max(1,ceil(Q^3/X^2))`. For `Q<q<=2Q` and `|a|>H_Q`, energy `O(A^2 (X Q+Q^3)/H_Q)=O_C(A^2 X^2)`. The inequality uses `Q<=2D=O_C(X)`.

Sum by Minkowski over O(log(2X)) denominator bands. The sum of both discarded parts has energy `O_C(A^2 X^2 log^2(2X))`. With `A=O(log(2X))`, this is `O_C(X^2 log^4(2X))`. This is an unconditional reduction for a dyadic interval, and extends by Minkowski over O(log X) dyadic divisor intervals in a bounded multiple of X. It does NOT rely on independence of the quotient shells or on short-interval Mobius conjectures.

## 3. Exact remaining finite spectral problem

Let `S` consist of the distinct primitive frequencies with `Q<q<=2Q`, `Q>=Q0` and `1<=|a|<=H_Q`, with a odd and coprime to q. Use coefficients `c_lambda=(2/(pi*i))*B_q/a`. Let `delta=1/(4X)` and

```
G_X = integral_R |sum_{u<lambda<=u+delta} c_lambda|^2 du
    = sum_{lambda,nu in S} c_lambda conj(c_nu) (delta-|lambda-nu|)_+.
```

Plancherel for the sliding window: its Fourier transform is the exponential sum times a phase times `sin(pi*delta*t)/(pi*t)`. For `X<=t<=2X` the multiplier modulus is at least `2 delta/pi`. Consequently

```
Integral_X^{2X} |T_residual(t)|^2 dt <= (pi/(2 delta))^2 G_X.
```

In particular `G_X=O_epsilon(X^epsilon)` for every epsilon>0 is sufficient for the required dyadic energy bound. It is NOT asserted necessary or equivalent to RH. The transfer from these energies to the global MBR detector must still use the existing detector identity and all sectors (including relevant endpoints); this note does not prove that transfer in Lean.

For `w_d=mu(d) log(d) w(d/D)`, if `q>D` then `B_q=w_q` and the `a=1` band is exactly an aggregate of short weighted Mobius sums, typically of length `D^2/X`. The new criterion requires aggregate quadratic cancellation, not a bound on every short interval. For q squarefree, `B_q=mu(q) sum_{g odd,(g,q)=1,D<gq<=2D} mu(g) log(gq)w(gq/D)/g`; for nonsquarefree q, `B_q=0`. These facts locate the remaining arithmetic, not a proof of cancellation.

The finite triangular identity has an O(M log M) algorithm for M frequencies: sort the entry/exit endpoints `lambda-delta` and `lambda` and integrate the squared running coefficient sum. The prefix-sum version is another O(M log M) algorithm. `verify_spectral.py` checks the grouped coefficients and the direct, sweep and prefix triangle forms in exact rational arithmetic for six examples. Numerical tests with real Mobius weights and Rademacher signs on the same squarefree support are exploratory only; the script omits the common factor `2/(pi*i)` in the coefficient convention.

## 4. Corrections to the baseline

* The RH bound for the summatory Mobius function does not by itself imply square-root cancellation in every short interval. The short-shell energy heuristic in section 8.9 is not a proved equivalence, and shell decorrelation is not established.
* For shifted intervals, the divisor count discrepancy bound can use the SAME coefficient mass: `floor((b+L)/m)-floor(b/m)-L/m = {b/m}-{(b+L)/m}`. Its absolute value is at most 1, not 2. This is a direct way to retain the U^2 constant in Abel's shifted-range argument. Merely subtracting two prefix bounds would give 2U^2.
* Overlap between the periodic-sector cutoff `X^(1/2+epsilon) U^2` and the small-sector cutoff `X^(2/3)` requires `U^2 <= X^(1/6-epsilon)`. Fixed U eventually meets it; a growing U needs a strict margin. Above U, `II' = mu - I'` on coefficients, not literally mu before the periodic residual is removed.

## 5. Replay evidence

Vercel existing sandbox `aegis-rh-lean-evolution`, session `sbx_2df8jBQ5N9u6CN358OI9xf6T19UH`, command `cmd_3db205c61e3946a69b397d57d72c` exited 0. It ran Lean `--threads=1 --trust=0`, then `leanchecker`; all five theorems have only `propext, Classical.choice, Quot.sound`, and no warnings on the final replay.

The first attempt imported all Mathlib and exited 137. Using narrow imports solved the problem. The final source was reproduced locally and its SHA-256 matches the remote receipt exactly. A new snapshot was attempted but returned `410 sandbox_stopped`; therefore the remote `.olean` is not in this package. Receipt hashes record the observed remote output; no claim is made that the lost binary was recovered. No modification to PR #102 or other branches was made, to avoid conflicting with Claude's current work.

Open: full Fourier grouping and large-sieve transfer in Lean; finite residual `G_X=O_epsilon(X^epsilon)`; RH.

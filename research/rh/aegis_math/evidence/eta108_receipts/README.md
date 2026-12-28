# ETA108-01: receipt check of `AEGIS-Bagua-Eta108-Artin-437-2812.zip`

Drive `1St1thBI9oUC3q4EDiIHeVkobhuFrgpMV`, sha256
`a10cbe0ef9be88f28821c1a8a6ba752e60d73aed72477b28c5102f81ca4b7ccd`, 28.12.2026. No Lean run here.

* `sha256sum -c SHA256SUMS`: 166/166 OK (`sha256sum-c.out`).
* `python3 -I verify.py` (reads recorded outputs, runs no Lean): RC 0 (`verify.out`). It reports
  2215 compiler records, 2214 checker records, 151 roots whose axioms are within [propext,
  Classical.choice, Quot.sound] and which have `upstreamNewLib = 0`, and 65 roots rechecked with the
  private-proof patch.
* Research Lanes: the 26 entries of `evidence/laneidx.json` have the git blob ids of
  `erh-cyclotomic` at Aegis-Omega/aegis-omega-aegis-research-lanes
  `f6513ca2d10dd5d9eca3c33e8d813bb611799229` (`lanes-f6513ca2-erh-cyclotomic.tree`).
* Scale: the nine `original/Scales` files are byte-identical to files in the sources of
  `AEGIS-Scale-957.zip` (sha256 `fdd1ba7a…`).
* Pin: Lean 4.37.0-rc1 `0b77e129`, Mathlib `31ce06ea`, TauCeti `1fb0789b`. It is not installed
  here, so nothing was replayed. One TauCeti module,
  `TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified`, has no completed checker record
  (SIGTERM for memory); the package's patch check covers a variant of it.

Statements read from `evidence/Audit*.log` (CHECKED_TYPE):

* Without hypotheses: `Bagua.factorization` (K Galois, Gal(K/ℚ) ≃* Multiplicative (Bits r), r ≥ 1,
  Z a Dedekind zeta function of K: Z s = ζ(s) ∏_m L(s, χ_m) for s ≠ 1); `EtaRay108.low_hecke` (the
  Hecke L-functions of ψ and ψ² are nonzero for 0 < Re s < 1, |Im s| ≤ 5/4);
  `EtaRay108.eta108_psi` (the eta-product coefficients are those of ψ, for every m);
  `EtaRay108.cubic_low`; `PrimeOrbit.product_and_order`; `PrimeOrbit.threshold`.
* With `AegisERH.DirichletLZerosOnLine`: `PrimeOrbit.commutative` (ERH for abelian K);
  `QuadraticStrip.quadratic`; `EtaRay108.after_dirichlet` (DedekindERH E and DedekindERH K are each
  equivalent to `mellin EtaFricke108.φ s ≠ 0` for 1/2 < Re s < 1, Im s > 5/4).
  `EtaRay108.frontier` gives DedekindERH K ⇔ DedekindERH F ∧ the same condition, without that
  hypothesis.
* `PrimeOrbit.after_abelian` needs, besides `DirichletLZerosOnLine`, the hypothesis
  `∀ s, OffLine s → residual a s < degree K`, which is not proved.

Nothing in the package proves `SampleInput`, GRH or RH without hypotheses, and the package says so.
Evidence kinds: `external_claim` (recorded Lean and leanchecker logs, receipts consistent).

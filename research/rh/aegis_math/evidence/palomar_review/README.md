# PALOMAR-REVIEW-01: offline check of the Palomar 437 packages on Drive

No Lean run, no network. `palomar_check.py` (this directory) reruns every check below from the
unpacked downloads and earlier AEGIS records; its output is `review.out`.

## Packages

Drive folder "AEGIS · Palomar · Lean 4.37.0-rc1 · 05583615263e", described in the Google Doc
HANDOFF §7.30 by the session that made it:

| File | Bytes | SHA-256 | Internal sums |
|---|---:|---|---|
| `AEGIS-Palomar-SOURCE-437.zip` | 5,074,777 | `78b6cee733210ef89ad62a364039dcf0398f777eab22a24e3191d48351bfc118` (the hash in §7.30) | 1,366/1,366 OK |
| `AEGIS-Palomar-EVIDENCE-437.zip` | 8,577,295 | `593700a6e2af7a7bb77f3f979da6e0545af3707e49724a02fb13b1ea403d33e8` | 836/836 OK |
| `00-AEGIS-Palomar-REPLAY-437.zip` | 24,326 | `aaf8be2836d781a578c98ee4bca916da2dfb698b6f35c370c31c671fad1292b1` | 26/26 OK |

The 34 export parts `Palomar437-C01`–`C08` and `S01`–`S26` have the names, Drive ids and sizes listed
in the replay package's `verified-drive.json` (`drive-listing.tsv` is the Drive listing). Their
contents were not downloaded, so their hashes are not checked here.

## Results

- **Saved receipts.** `replay.py --receipts --negative` reads `previous/` only: Comparator
  `accepted`, RC 0, with statements, axioms and the Lean kernel `success`; con-ron RC 0 with
  "accepted 136018 declarations (--verified)"; NanoDa RC 0; both negative controls RC 1 (the altered
  `AegisSpec.All` and the original configuration that listed the eight definitions as holes).
- **Tools.** The 16 pinned rc1 files (`lean`, `lake`, `leanchecker`, `nanoda_bin`, `con-ron` and
  the libraries) equal the installed Lean 4.37.0-rc1.
- **Statements.** The `AegisSpec` block of `Challenge.lean` equals `src/AegisMovingStatementV1.lean`
  and the statement module of AEGIS-Moving-2812. `trivialZeros`, `IsDedekindZeta` and
  `ExtendedRiemannHypothesis` equal the official `RiemannHypothesis.lean` (blob `d6156442`).
  `Generalized` is the official GRH theorem header as one universally quantified proposition.
  `All := _root_.RiemannHypothesis ∧ Lines`. `Solution.lean` proves the five targets `rh`, `grh`,
  `dirichlet_strip`, `erh` and `joint` from `Inert.inert_riemannHypothesis`, the three components
  of `Moving.simultaneous` and `Moving.joint`.
- **Port.** `SOURCE_MAP.tsv` has 1,349 rows, all current hashes match. The 59 changed modules
  differ from their Join or Moving originals only in `module`, `public import` and
  `@[expose] public section` lines. The 1,009 OAI files equal the Join or Moving copies. 264 of the
  279 Tau Ceti files have no earlier copy here and were not compared. The import closure of
  `Solution.lean` is all 1,349 modules plus Lean and Mathlib.
- **Attribution.** Section H of `review.out` lists every module whose text names Alpöge, grh-lean
  or the riemann-hypothesis formalisation, with its declarations in the two kernel closures of
  MOVING-02 (`../moving_replay/`; both owner tables equal the package receipts). No owner is in
  grh-lean's `New.` or `Lib.` namespaces. `Inert.inert_riemannHypothesis` contains 169
  declarations from six such modules: `AegisTwistStripV1` 29 (its header credits the twist choice
  and the Mellin transform of a truncated Möbius theta series to Alpöge et al.), the ZL modules
  `AegisLandauZLShimV1`, `AegisMeshZLV1` and `AegisObstructionZLV1` 13 (Alpöge's definitions
  restated as ZL definitions with the same bodies), and the Q20 modules `AegisDirichletThetaV1`
  and `AegisPolyaVinogradovV1` 127 (statements in the shape of grh-lean lemmas, AEGIS proofs).
  `Moving.joint` adds 23 from four modules: `AegisERH.Reduction` 4 and the Tau Ceti files
  `Coset.Fiber`, `DirichletCharacter.Conductor` and `Ideal.Norm.AbsNorm`, adapted from grh-lean,
  19. The Palomar README and `formalization.yaml` state this dependence and claim neither priority
  nor independence.
- **Graph summary.** `bind/closed/graph.json`: `joint` 138,631 declarations with 21,454 OAI in 941
  modules and 191 Tau Ceti in 28; `rh` 125,770 with 19,735 OAI in 864 modules and no Tau Ceti.

## Kind

The Comparator, con-ron and NanoDa results are the Palomar session's local records and were not
rerun here. The statement, port and attribution checks are source-level. The kernel record for
this proof on this host remains MOVING-02 (Lean 4.34.1). Kinds are not promoted.

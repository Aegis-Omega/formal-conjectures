# MOVING-RECEIPTS-01: receipts of AEGIS-Moving-2812 and its Inert-9239 base

No Lean run for this entry. The kernel replay is MOVING-02.

| Package | Drive id | SHA-256 | Files |
|---|---|---|---|
| `AEGIS-Moving-2812.zip` (7,365,493 B) | `1thtj72lA4rh_wM6RtNajX3m6IYKQtQnw` | `f5ebd4a96a4c826e196309acc5d2dd0b09096e67960feb7821863bd5c5e7a791` | `sha256sum -c` OK |
| `AEGIS-Inert-9239-2812.zip` (9,063,895 B) | `1i4msbKb_K3HVRkVwdFdne-KlgwFRdf6d` | `7b0872a1dabb83f05aaad80169f140d155d222e9814baca4029700f95779aa73` | 1,054 files, `sha256sum -c` OK; equals the hash in the Moving README |

## Stored evidence

`verify.out` and `verify-base.out`: the package's `verify.py` (standard library only; reads the
stored closure data, runs no Lean) gives RC 0 without and with `--base`
(`sources 974 + 133, base matched`). Closures: `Moving.joint` 136,765 declarations
(21,462 OAI declarations in 941 OAI modules), `AegisSpec.All` 60,341 (no OAI),
`relative_order` 122,922, `continued_erh` 133,421, `Primitive.generalized_riemann_hypothesis`
136,746, `dirichlet_strip` 136,542, `Inert.inert_riemannHypothesis` 124,087 (19,740 OAI in 864
modules). Axioms: `Classical.choice`, `Quot.sound`, `propext`. `verify.py` also requires that no
owner is in `New.`, `Lib.`, `OAI.NumberTheory.GRH.` or `OAI.NumberTheory.ERH.`, and that
`arithmeticBound` and `gainLowerBound` are in the closure.

## Statement

`official-104.out`: `receipt/official.lean.txt` is git blob
`d61564428c03040e5d0161bc03721333dabdea19`, which is
`FormalConjectures/Millennium/RiemannHypothesis.lean` at the #104 head `9cdc996b` and at `57cf1da9`.
`src/AegisMovingStatementV1.lean` imports only Mathlib. In namespace `AegisSpec` it restates
`trivialZeros`, `IsDedekindZeta`, `ExtendedRiemannHypothesis` and `Generalized` with the text of the
official file, and adds `DirichletLZerosOnLine`, `NumberFields`, `Lines` and
`All := _root_.RiemannHypothesis ∧ Lines`. `src/AegisMovingJointV1.lean`:

    theorem simultaneous : AegisSpec.Lines.{u} :=
      ⟨continued_erh, lines, Primitive.generalized_riemann_hypothesis⟩
    theorem joint : AegisSpec.All.{u} :=
      ⟨Inert.inert_riemannHypothesis, simultaneous⟩

The official file marks RH and GRH as `research solved` with a formal proof link, and ERH as
`research open`.

## OpenAI provenance

`oai-provenance.out`: openai/math was fetched at exactly
`0a7d702ba75db81ba09de7600adeefcd637588c1` (223,487 files). All 1,010 Moving rows and all
929 Inert rows of the provenance tables have the upstream blob at `lean/<path>`. The 1,009 and 928
shipped files match their vendor blob and SHA-256 (`Primes/Select/Proof.lean` is not shipped).
`oai-header-diffs.txt`: the vendored files differ from upstream only in the first 13 upstream
lines (header, `module` line and imports).

`openai-math-0a7d702b-readme-head.txt`: the repository holds "mathematical manuscripts and
supporting proof artifacts produced by an unnamed internal OpenAI model".
`openai-math-0a7d702b-history-line28.txt`: "The extended Riemann hypothesis for Dedekind zeta
functions" (family 384, December 11, 2026). `openai-math-0a7d702b-catalogue.txt`: its
formalization lists `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` (`Main.lean`),
`OAI.NumberTheory.GRH.generalized_riemann_hypothesis` and
`OAI.NumberTheory.ERH.extended_riemann_hypothesis` (`FormalConjectures.lean`). Neither file is
vendored in Moving or Inert (JOIN-REVIEW-01, `oai-terminal-theorems.tsv`).

## Correction

In chat I said, without searching Drive, that no RH, GRH or ERH proof independent of Alpöge
existed. That was wrong: these two packages were on Drive (13:36 and 14:19 UTC), and their stored
closure data contains no grh-lean `New.` or `Lib.` constant.

Evidence kind: `external_claim` (stored kernel evidence, receipts consistent). Nothing is promoted.

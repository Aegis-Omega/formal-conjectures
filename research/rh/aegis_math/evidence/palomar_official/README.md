# PALOMAR-03: check of the official Palomar run

2026-12-29, Claude. Triggered by the operator's forwarded status "Stanje u 02:21 CET", which says:

* SOURCE-437 is public with 1,351 Lean files, at the unchanged commit `3105cc50`.
* The official Palomar run 52412320096 passed all five targets with Lean, con-ron and NanoDa, and no non-standard
  axioms. It finished at 01:09 CET.
* The public registry has no record yet.

Google Doc §7.36, written by another session, reports the same. This is a re-check by reading: no Lean run, no CI.
The full output is in [`check.txt`](check.txt).

## Checked

* **Public repository.** The default branch of `Aegis-Omega/AEGIS-RH-GRH-ERH` has HEAD `3105cc50` (2026-12-28
  23:48:53 +01:00, "SOURCE-437: approved pinned RH, GRH and ERH formalization sources"). Its tree `f1393733…` equals
  the git tree built from the files of `AEGIS-Palomar-SOURCE-437.zip` (`78b6cee7…`): 1,367 files, of them 1,351
  `.lean`.
* **Report.** The Drive copy `mechanical-report-495ge8f9etx9.zip` (Drive `1etmiX2F7uGuONwEW4eMdDPIJ-4uci0I7`,
  sha256 `2ddd4cd7…`) holds [`mechanical-report.json`](mechanical-report.json) (sha256 `5def17ae…`). Both hashes are
  the values in §7.36. The report records:
  * `status: pass` and `stage: complete`, with `checked_at` 2026-12-29T00:09:17Z, which is 01:09:17 CET;
  * workflow run 52412320096 of `PalomarRegistry/PalomarSubmission`, pipeline commit `e6254aed` (the current HEAD of
    that repository), profile `palomar-namespace-16x32-v1`;
  * source commit `3105cc50` and submission `495ge8f9etx9`.
* **Kernels.** In the report, Comparator checks the five theorems with permitted axioms `propext`, `Quot.sound` and
  `Classical.choice`. Its log ends with "Lean default kernel accepts the solution / Your solution is okay!". con-ron
  reports `accepted 136018 declarations (--verified)` with exit 0, and NanoDa exits 0. The `errors` and `warnings`
  lists are empty. `existing_id` is `null`, and `formalization.review_status` is `self-assessed`.
* **Fingerprints.** The report's seven file fingerprints are for `Challenge.lean`, `Solution.lean`, `comparator.json`,
  `lake-manifest.json`, `lakefile.toml`, `LICENSE` and `formalization.yaml`. All seven equal the repository files at
  `3105cc50`. `comparator.json` is also the configuration used in the local replay PALOMAR-02 (`1563ebf0…`).
* **Phases.** The report runs these steps in order:
  1. Mathlib from the trusted cache;
  2. a canonical challenge built from `Challenge.lean`;
  3. challenge export;
  4. solution build (239 s);
  5. solution export;
  6. Comparator (282 s);
  7. con-ron (34 s);
  8. NanoDa (52 s).

  So on Palomar's runner both exports were made from the published source. That covers the open item of PALOMAR-02
  there, though not on this host.

## Not checked

* **The run itself.** The report is a copy saved by another session. The run and its artifact were not read through
  the GitHub API, because `PalomarRegistry/PalomarSubmission` is not attached to this session (anonymous git reads
  only). The report's content agrees with every check above.
* **The public registry entry.** I found no lookup path for a repository in PalomarSubmission's code:
  `data.palomar-registry.org` serves one document per question and has no index. Not re-checked here.
* **Editorial review and registration.** Both need the maintainer's own sign-in at `submit.palomar-registry.org`.

## Kind and attribution

The official result is lean_kernel on Palomar's runner, as its report records it; it was read here, not rerun.

The report's provenance lists the sources the work adapts:

* Alpöge, "Note on the Riemann Hypothesis";
* OpenAI, "The extended Riemann hypothesis for Dedekind zeta functions".

It lists `openai/math` OAI and Tau Ceti as builds-on. It also lists the Research Lanes `erh-cyclotomic` and the
formal-conjectures AEGIS1912 extensions as adapted, and `leanprover-community/riemann-hypothesis` as related. This
agrees with PALOMAR-REVIEW-01. No priority or independence claim. No upstream PR.

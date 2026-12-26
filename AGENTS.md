# Agent guidelines

Formal Conjectures states open mathematical problems in Lean 4. It is a statement
repository, not a proof repository: almost every problem is `sorry`.

**Do not add solved problems from arXiv (`FormalConjectures/Arxiv`), the OEIS
(`FormalConjectures/OEIS`), or MathOverflow (`FormalConjectures/Mathoverflow`). New
additions of solved problems from these sources are out of scope, even if they were settled
recently; add only open problems.** Solved statements belong here only as variants alongside
an open conjecture in the same file, as part of a dedicated problem list, or when updating
an existing `research open` entry after it is solved.

[CONTRIBUTING.md](CONTRIBUTING.md) is the reference for conventions, folders, and attributes.
Also follow any `README.md` in the directory that you change.

Use these detailed guides when the task needs them:

- [PROOFS.md](PROOFS.md) for proofs and `formal_proof` claims
- [STATEMENTS.md](STATEMENTS.md) for adding and reviewing statements

Do not disable the Palomar entry linter (`linter.style.formal_proof_palomar`) for a new link.
For a `research solved` problem, link `formal_proof` to a [Palomar](https://palomar-registry.org/)
entry. If no entry exists, create one first, then link to it. When a statement already has a
GitHub `formal_proof` link, do not replace it. Add the Palomar `formal_proof` link in addition,
and keep the declaration's existing `set_option linter.style.formal_proof_palomar false in`.

## AEGIS RH proof research preflight (AEGISOverlay, AegisRH, research/rh)

For AEGIS-related RH work, first inspect the effective repository instructions,
exact Git head, pinned Lean/Mathlib versions, existing caches and prior verified
checkpoints. Search the actual source trees of formal-conjectures, AEGIS-OMEGA,
research-lanes, and available Library archives before introducing a new theorem
or declaring a dependency absent. Deduplicate byte-identical sources by Git
blob; never silently substitute different historical versions of a module.

Model the RH proof landscape as an **AND/OR graph**: alternative sufficient
routes are OR branches, while hypotheses jointly needed by one theorem form
an AND branch. Record each exact proposition, quantifier domain, imports,
source SHA, producer, consumer, and kernel status. Before choosing any alleged
final missing premise, test whether it is route-only, already proved elsewhere,
stronger than needed, contradicted by a known source counterexample, or truly
open. An unavailable compiler, cache, CI runner, import, or unmerged branch
is not a mathematical disproof.

Reuse complete existing proofs and compose source-backed results across Weil,
CvS/tau, Krein/Feshbach, Abel/Suzuki/Bombieri, Li/Hadamard, and Coq whenever
their types permit. Do not create new hcross/hselect/hprime-style assumptions
just to obtain a conditional terminal theorem. If one chosen route fails,
preserve its valid results and continue checking viable alternatives.

Validate changed targets incrementally with pinned Lean/Mathlib and existing
checkpoints; do not launch full CI merely to diagnose one import. Distinguish
mathematical truth, formal theorem statement, kernel replay, CI status, and
protected-main integration. Claim unconditional RH only with the exact
canonical theorem term, audited axioms, and reproducible kernel evidence.
No protected-main merge, production change, credential access, or new spending
without explicit authorization. Never stop at a status report when an
authorized, executable source composition remains available.
Stop and report instead of producing a new package when the open goal
(`checks/Remaining.log`) is byte-identical to an earlier one, or is shown to
imply a zero-free half-plane or RH.

### Execution and evidence discipline

Before modifying a branch, refresh its actual HEAD and inspect the matching
workflow runs, recent changes and reusable receipts. Prefer an existing
verified producer over a new implementation. Combine related fixes into one
tested commit; do not trigger a second run of the same inputs to get a new
status report. Preserve active expensive checks and their evidence.

For closure tooling changes, run
`python3 -m unittest discover -s scripts/closure -p 'test_*.py' -v`
before requesting a Lean build. Reuse local objects only when their source,
dependency bytes, object parts and log receipt agree; also verify the external
build context before cross-environment reuse. Never interpret a source stamp
or a synthetic test as kernel proof.

For each delivered change record the exact commit, changed files, reused
evidence, actual test command and exit status, and any blocked proof step.
Check the remote HEAD again after an authorized push. A queued, cancelled,
skipped or timed-out run is not a PASS. Do not promote a narrower certificate
to the status of a stronger theorem.

## Start with existing code

Follow the style of an existing file. Start by copying one from the same directory.

Search Mathlib, `FormalConjecturesForMathlib/`, and nearby problem files before you add a
definition, API, or notation. Search names and documentation with `rg`. Use `#check` to confirm
the type of a candidate declaration.

Put each problem in `FormalConjectures/<Source>/`. Keep closely related variants in the same
file. Put reusable mathematics in `FormalConjecturesForMathlib/`. That directory must not
contain `sorry`.

`FormalConjecturesTest/` tests only the repository tooling in `FormalConjecturesUtil/`. Do not
add tests for `FormalConjecturesForMathlib/` there. Put lemmas and sanity checks for a shared
definition in the `FormalConjecturesForMathlib/` file that defines it.

Problem files normally import only `FormalConjecturesUtil`.
`FormalConjecturesForMathlib/` files import only the required Mathlib modules.

## State the source faithfully

Read the cited source. Make the Lean statement, its docstring, and the source agree. Check the
order and scope of quantifiers, bounds, hypotheses, and all variants. Test empty and smallest
inputs. See [STATEMENTS.md](STATEMENTS.md) for the detailed checks.

State the unknown of a value question as a definition `<theorem>.answer := sorry` before the
theorem, and refer to it by that name in the statement. A tautological value is not a
mathematical solution.
Tag a theorem with `@[question]` when the source asks a yes-or-no question, and with
`@[question value]` when it asks for a value, rather than makes a claim.

## Write clear documentation

Write documentation in simple, concise technical English. Prefer short sentences, common
words, and one instruction or claim per sentence. Remove repetition and details that do not
help a contributor complete the task.

Use the same style for all repository communication. This includes issues, pull requests,
reviews, and comments.

Give each module a docstring with its sources. Give each `research open`, `research solved`,
and `textbook` theorem a concise docstring that states the problem. Explain a non-obvious domain
restriction when it is needed to exclude a degenerate case.

Use LaTeX for mathematics in problem docstrings. Use code formatting for Lean and Mathlib API
names. Do not put review notes or a proposed proof of an open problem in a Lean file.

## Keep the Lean simple

- Follow Mathlib naming conventions.
- Use local notation for notation that is specific to one problem.
- Omit type annotations that Lean can infer.
- Write placeholders as `by sorry`.
- Keep AMS tags in ascending order, such as `AMS 15 51`.
- Do not use a global `open Classical`. Use `open scoped Classical in` or provide a local
  `Decidable` instance.
- Do not add placeholder definitions, incomplete types, unused imports, debug code, or commented
  out code.

## Build the changed scope

Build every module that you change. Do not build the whole project locally for a problem-file
change.

```bash
lake --wfail build 'FormalConjectures.ErdosProblems.«361»'
```

Use the wider target only when the changed scope requires it:

```bash
lake --wfail build FormalConjecturesForMathlib  # shared definitions
lake --wfail test                               # repository utilities
```

`--wfail` turns warnings into failures, as CI does. Fix every warning in the changed scope.

## Write a readable pull request

Keep the pull request description concise and easy to scan. State what changed, why it changed,
and how you checked it. Include only formalisation choices, limitations, or reviewer notes that
affect the change. Remove narration, repetition, and unrelated detail.

Put reviewer notes in the pull request, not in Lean comments. To close several issues, repeat
the keyword: `Fixes #1, fixes #2`.

Before requesting review, check that:

- each changed module builds with `--wfail`
- each problem theorem has one `category` and at least one AMS tag
- module and theorem docstrings follow the source and cite it
- the statement handles its boundary cases
- `FormalConjecturesForMathlib/` contains no `sorry`
- the diff contains only intended files and changes

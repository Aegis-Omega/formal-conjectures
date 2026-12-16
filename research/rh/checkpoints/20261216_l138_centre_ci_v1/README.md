# L138 CentreIntervals: sharded kernel check

`CentreIntervals` (`codex_l138/hb/CvSL138ChecksV1`) states that every entry
`lowerForm i j` of the centred L138 matrix lies in the interval of the packed
witness (radius 1 at scale 2^-112). It was the last open hypothesis of
`compressedGap_nonneg_of_checks`. The allowance half was closed in CI run
47645691140.

## Numeric pre-check

`lowerFast i j` (the same Lean function the kernel evaluates, run with `#eval`
on Lean 4.33.1) was computed for all 258,840 pairs i <= j and compared with
both witness entries (i,j) and (j,i): 0 failures. The smallest slack is at
(24, 715), 6.19e28 units of 2^-224. This is not a proof. The proof is the
kernel run below.

## Kernel route

* `CvSL138CentreFastV1.centre_of_upper` and `CvSL138CentreRangeV1.upper_of_range`
  reduce `CentreIntervals` to `checkRange (upperRow E) 0 719 = true` for
  `E i j = (witness i).entries.getD j ⟨0,0⟩`.
* `gen_centre.py` writes 129 modules `CvSL138CentreUpperNNV1`. Each chunk
  theorem runs `decide +kernel` on at most 48 pairs, which keeps one
  declaration under about 5 GB. A test with 360 pairs in one declaration
  ran out of memory. Chunks join into rows and rows into ranges with `joinRanges`.
* `CvSL138CentreJoinV1` (built in the base job) proves
  `centreIntervals_of_upper` and `compressedGap_nonneg_of_upper`.
* `CvSL138CentreIntervalsV1` (final job) proves `upper_all`, `centreIntervals`
  and `compressedGap_nonneg` with no hypotheses on the checks.

The base job restores the 868 digest-bound objects of run 47645691140
(`release.sha256`) and compiles the PR 101 witness chain from source
(`CODEX_SHA` tree). Every module is compiled with `lean --trust=0` and checked
with `leanchecker`.

## Scope

`compressedGap_nonneg` is the Gram bound for the L138 projector. Turning it
into `WindowArithmeticNonpositiveV1` for half-width 13/16 still needs the
`hB` chain (`CvSL138ActualGapV1`, `CvSL138AnalyticInputsV1`, `CvSL138HBV1`,
window interface). Windows above 13/16 remain open, and RH is not proved here.

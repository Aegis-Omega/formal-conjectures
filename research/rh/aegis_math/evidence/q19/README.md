# Q19 evidence (local runs in a Claude session, 2026-12-21)

Source: formal-conjectures `split` @ `8db0e4268ab2edd998ae19913cd6e8ed160664e6`, Lean 4.33.1, Mathlib `0df444a3`. No full replay, no remote CI.

| Path | What |
|---|---|
| `cover/CoverCodim.lean` | `New.cover_transfer`, `New.Data.square_cover_of_codim`, and an `example` recovering `square_cover` |
| `cover/stdout_stderr.txt`, `exit_code.txt`, `run.txt` | `lean --trust=0` output (axioms only), RC=0, command and LEAN_PATH |
| `sixth/SixthCodim.lean` | the above plus `AegisOmega.Discrete.Lift.sixth_balance_of_codim` (body of `sixth_balance`, cover call replaced) |
| `sixth/stdout_stderr.txt`, `exit_code_and_wallclock.txt` | `lean --trust=0` output, RC=0 |
| `deps/Deps.lean`, `deps/DepsCodim.lean` | metaprograms: transitive constants (types and bodies) of the named declarations, checked for `log_N_mem`, `piN_mul_star`, `N_prime`, `N_modEq_one_q₂_sq`, `f_div_N_sub_one_le` and their direct users |
| `deps/*.stdout_stderr.txt`, `exit_codes.txt` | scan output, RC=0 |
| `n_le_pow/NLePow.lean` | `New.Data.le_pow_of_log_le` (any `p > 0` with `log p ≤ 30·m·log b` gives `p ≤ b^(60n)`), `example` recovering `N_le_pow`, `New.Data.le_pow_of_le_N` |
| `n_le_pow/stdout_stderr.txt`, `exit_code.txt` | `lean --trust=0` output (axioms only), RC=0 |
| `level_lower/LevelLower.lean` | `New.Data.mul_jetSize_sub_le_of_lower`: from `logLevelTarget − δ ≤ log N`, the excess is `≤ 63/2·a·log b + a·δ`; `example` recovering `mul_jetSize_sub_mainPrimeSum_sub_le` at `δ = 0` |
| `level_lower/stdout_stderr.txt`, `exit_code.txt` | `lean --trust=0` output (axioms only), RC=0 |
| `command.sh` | the four commands |
| `MANIFEST.sha256` | sha256 of every file here except itself |

Axioms reported for `square_cover_of_codim`, `sixth_balance_of_codim`, `le_pow_of_log_le`, `le_pow_of_le_N`, `mul_jetSize_sub_le_of_lower`: [propext, Classical.choice, Quot.sound]. No `sorry` in any checked `.lean` file. The scans are environment inspection, not a kernel or replay result. An empty `time.txt` from a failed `/usr/bin/time` attempt was not included.

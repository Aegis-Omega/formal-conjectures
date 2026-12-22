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
| `second_moment/SecondMomentLower.lean` | `mainSecondMoment_ratio_of_lower` (lower side loses `2·f·k·δ`), `mainSecondMoment_ratio_ge_of_lower` (`b^(11kf) ≤ ratio` for `0 ≤ δ ≤ logB/8`), `example` at `δ = 0` |
| `second_moment/stdout_stderr.txt`, `exit_code.txt` | `lean --trust=0` output (axioms only), RC=0 |
| `second_moment/probes/` | diagnostic probes and logs: `Diag1` unmodified copy (RC=0); `Diag4` lower end only (both sides fail); `Diag5` upper end only (left fails); `Coef1`, `Coef15` (linarith fails at δ-coefficient 1 and 3/2); `Coef2` (passes). Failed probes are not proofs of optimality. |
| `exp_slack/ExpSlack.lean` | arithmetic core of consumers: `energy_exp_nine` (EnergyEstimate.lean:314 exponent holds with 9), `energy_exp_eight_fails` (instance where 8 fails), `moment_exp_one` |
| `exp_slack/stdout_stderr.txt`, `exit_code.txt` | `lean --trust=0` output, RC=0 |
| `nine/NineConsumers.lean` | the six call sites of `IsAdmissible.mul_identitySecondMoment_le` re-proved from `h9 : b^(9kf)·𝒟_id ≤ 𝒟_main` (`*_of_nine`) |
| `second_moment_nine/SecondMomentNine.lean` | `mainSecondMoment_ratio_ge_nine_of_lower`: `b^(9kf) ≤ ratio` from the lower side of `mainSecondMoment_ratio_of_lower` (hypothesis) and `δ ≤ 9·logB/8` |
| `log_n_lower/LogNLower.lean` | `logLevelTarget_ge_sharp`, `log_N_mem_Icc_of_lower`, `hasLogBound_log_N_of_lower` |
| `deps_window/DepsLevel.lean`, `DepsTop.lean` | scans: `levelFee_*`, `level_colength`, and the full closure of `sixth_samples`, for the users of `log_N_mem` and its descendants |
| `lower_window_exists/LowerWindowExists.lean` | `Parameters.logLevelMin_ge_sharp`, `Parameters.exists_prime_log_mem_Icc_mul_star_eq_of_lower` (level and norm witness in the window shifted down by δ) |
| `second_moment_nine_joined/SecondMomentNineJoined.lean` | `mainSecondMoment_ratio_of_lower` (recompiled), `mainSecondMoment_ratio_ge_nine_of_window`, `pow_nine_mul_identitySecondMoment_le_of_window` (field form), `example` at `δ = 0` |
| `data_lower/DataLower.lean` | lowered window through every reader of `Data.log_N_mem`: `logLevelTarget_ge_sharp`, `log_N_mem_Icc_of_lower`, `hasLogBound_log_N_of_lower`, `hasLogLower_N_of_lower`, `five_le_N_of_lower`, `mainSecondMoment_ratio_of_lower`, `mul_jetSize_sub_mainPrimeSum_sub_le_of_lower`; `#window_check` closure scan |
| `*/out.txt`, `rc.txt`, `outTop.txt`, `rcTop.txt`, `command.sh`, `lean_path.txt` | outputs (RC=0), commands, LEAN_PATH |
| `command.sh` | the four commands |
| `MANIFEST.sha256` | sha256 of every file here except itself |

Axioms reported for `square_cover_of_codim`, `sixth_balance_of_codim`, `le_pow_of_log_le`, `le_pow_of_le_N`, `mul_jetSize_sub_le_of_lower`, `mainSecondMoment_ratio_of_lower`, `mainSecondMoment_ratio_ge_of_lower`, `energy_exp_nine`, `energy_exp_eight_fails`, `moment_exp_one` and every declaration in `nine`, `second_moment_nine`, `log_n_lower`, `lower_window_exists`, `second_moment_nine_joined`, `data_lower`: [propext, Classical.choice, Quot.sound]. No `sorry` in any checked `.lean` file. The scans are environment inspection, not a kernel or replay result. An empty `time.txt` from a failed `/usr/bin/time` attempt was not included.

## Source bytes used for the recorded runs

The [archived manifest](https://github.com/Aegis-Omega/formal-conjectures/blob/0b883e7b7c0c6a91a84d37d56eb332e8060bd6c2/research/rh/aegis_math/evidence/q19/MANIFEST.sha256) pins the original inputs. The Lean files here add the standard repository header and a blank line. The bytes following that prefix are unchanged, including any existing attribution. The historical hashes, line numbers and output logs refer to the original inputs. Use the linked commit to reproduce those runs. The adjacent manifest checks this checkout.

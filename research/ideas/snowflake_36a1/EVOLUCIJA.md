# Evolucija Snowflake 36a1

| Date | Evidence | What the source says |
| --- | --- | --- |
| 2026-09-27 | AEGIS-OMEGA commit [`60229e6e28cb98f75095df0fc4969a2c044edfc7`](https://github.com/Aegis-Omega/AEGIS-OMEGA/commit/60229e6e28cb98f75095df0fc4969a2c044edfc7) | Earliest mathematical Snowflake source located in the searched Git history. The source opens with “Hasse–Weil bound for the affine curve y² = x³ + 1 over 𝔽_p”. The commit body specifies “p = 2 mod 3: cubing is bijective, N = p. p = 1 mod 3: N - p = J + conj J”. The Drive copy was created shortly after the commit on the same day and has the same opening. |
| 2026-10-02 | formal-conjectures commit [`ff5cd5d98399c9eeba059abe2e7b138d3d30aabe`](https://github.com/Aegis-Omega/formal-conjectures/commit/ff5cd5d98399c9eeba059abe2e7b138d3d30aabe) | “Restore all 30 removed Snowflake module checks”. This is the distinct log-2/log-3 project. Its changes concern workflow and unrelated Lean modules. |
| 2026-11-16 | AEGIS-OMEGA commit [`71fb72159d26f7e2709baea738a3ae2d6ea798d9`](https://github.com/Aegis-Omega/AEGIS-OMEGA/commit/71fb72159d26f7e2709baea738a3ae2d6ea798d9) | The exact source in main is Git blob `5cb766124849d254cda3fc9e27fee5b39adb85a`, identical to the September version. |
| 2026-12-06 | User's attached `CODEX_PROMPT_SNOWFLAKE_36.md` | “snowflake / Hasse krivulja y² = x³ + 1” and “Hasseov rascjep … je točno vortex parnost”. The user proposes testing the mod-9 pattern and the conductor-36 Hecke character for the actual curve. |

Search used `git log --all -i --grep=snowflake --grep=hasse`, path history for the Hasse module, the supplied attachment and Drive results for Snowflake and Hasse. The older Drive folder titled `snowflake` contains the `@sapphire/snowflake` ID generator. The September mathematical file is authored by Claude, so it gives a dated record of formalization. An earlier user-authored mathematical description was not located. The attachment supplies the user's wording for this experiment.

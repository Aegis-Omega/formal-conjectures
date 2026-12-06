# Zdravlje projekta — evidencija koju vode agenti

Agenti vode ovu evidenciju. Operator ne mora pratiti CI, PR stanja ni sigurnosna upozorenja.
Svaki agent dopisuje redak kad nešto promijeni ili primijeti.

## Trenutno stanje (2026-12-06)
| Stavka | Stanje |
|---|---|
| PR #102 (`claude/ideas-proboj-1796561429`) | DRAFT, namjerno. Istraživačka grana, ne merge bez razloga |
| Glava grane | 60b9d5e4, s mergeom maina (#103) |
| CI na 60b9d5e4 | CodeQL (JS/TS, Python) se izvršava; nema padova |
| Review threadovi | 0 otvorenih |
| Codex review | nije pokrenut zbog Codex usage limita. Nije greška u kodu |
| Dependabot (site/worker) | undici/sharp/ws popravljeni u #103 (3f724cda). Broj upozorenja treba ponovo provjeriti nakon rescana |
| Lean (MBR) | V1, MbrStep3Sig, MbrFourier, MbrStep3: trust=0 + leanchecker OK, samo standardni aksiomi |
| PR #101 | ne dira se |

## Dnevnik
| Vrijeme (UTC) | Agent | Događaj | Akcija |
|---|---|---|---|
| 2026-12-06 17:42 | — | PR #102 slučajno označen „ready for review“ | vraćen u draft (17:5x) |
| 2026-12-06 17:42 | — | Codex review pao: usage limit | ništa; nije nalaz |
| 2026-12-06 17:3x | Claude | push f87db4b4 odbijen jer remote ima merge maina | običan merge (60b9d5e4), bez force-pusha |

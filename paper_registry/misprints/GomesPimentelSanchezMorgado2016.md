# Misprints in Gomes, Pimentel and Sánchez-Morgado, *Time-Dependent Mean-Field Games in the Superquadratic Case*

The rules are in section 10 of `plan.md`, "Misprints".

**Record:** `paper_registry/GomesPimentelSanchezMorgado2016.toml`. **Source version:** `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex`, SHA-256 beginning `0e38ea1a400a`. Line numbers are of that file. It is a preprint of April 2015, so a misprint here may not be in the journal's version: none has been compared with it.

**How this list was made.** Written on 23 November 2026, when the rule to keep these lists was added. It gathers what the repository had already recorded: the `[[finding]]` blocks of the record, `paper_registry/analysis/GomesPimentelSanchezMorgado2015-2016.md` and `GomesPimentelSanchezMorgado2016-graph.md` (section 7.2), the note in `vault/Papers/GomesPimentelSanchezMorgado2016/`, and `docs/drafts/2026-11-18-gpsm-lemma-2-1.md` (section 5). Each row was then read at its lines in the source on 23 November 2026, and every row is there as described. **The paper was not read through for misprints.** One mechanical pass over the source, for labels defined twice, references to a missing label and doubled words, found nothing.

Rows 1 to 4 are in the proof of Lemma `techlemma` (Lemma 7.2 of the preprint), the one part of the paper that has been formalized and so read closely. None of the six affects an argument.

| No. | Item | Place | Printed | Meant | How the reading was checked | Found | Finding |
|---|---|---|---|---|---|---|---|
| 1 | Lemma `techlemma`, proof | line 1325 | "Because `0 < μ < 1`" | `0 ≤ μ < 1`, as in the statement at line 1306. The conclusion drawn on that line, `1 ≤ M < 2`, is the one for `0 ≤ μ`, and the proof works for `μ = 0` | In context: lines 1303 to 1368 read | Analysis of early November 2026, and the draft of 18 November 2026 | |
| 2 | Lemma `techlemma`, proof | line 1343 | A strict `<` in the display before condition (I) | `≤`: the two sides are equal when `υ = υ̃ = 0`, which the statement allows | In context. The draft of 18 November 2026 checked the inequality | Draft of 18 November 2026 | |
| 3 | Lemma `techlemma`, proof, Case I | line 1357 | `v(2 − M)`, with a Latin `v` | `υ(2 − M)`: the parameter is `υ` on both sides of it | In context | Analysis of early November 2026 | |
| 4 | Lemma `techlemma`, proof, Case II | line 1366 | "Fix `ν > 0` such that `0 < υw < 2 − M`" | "Fix `υ > 0`": no `ν` is used in the proof | In context | Analysis of early November 2026 | |
| 5 | Assumption `ag` (A2) | line 307 | The data are "`u_0, m_0`" | `u_T, m_0`: the terminal datum is `u_T` in the boundary conditions at line 227, and no `u_0` is defined | In context: lines 225 to 228 and 303 to 308 read. The subquadratic paper names the terminal datum `u_0` throughout, which is where the letter comes from | Inventory of 11 November 2026 (the record's entry `ag`); checked on 23 November 2026 | |
| 6 | Lemma `lem:lem1sec12` (Lemma 7.1) | line 1248 | "`θ, θ̃,>1`", with a comma before `>` | `θ, θ̃ > 1` | In context | 23 November 2026, while proposing the task `GPSM16-LIPSCHITZ-CLOSING` | |
| 7 | Corollary `cpi1` (Cor. 4.1), proof | line 862 | "Integrate (`eq:eq08`) in time over `(τ,T)`" | Over `(0,τ)`, as in the display `eq:cor1` (line 865) and the conclusion at time `τ` | In context: lines 852 to 870 read | Analysis of early November 2026; checked against the source on 4 December 2026 | |
| 8 | Corollary `cpi1` and Proposition `ppi2` | lines 858, 865 and 802 | `‖\|D_pH\|²‖_{L^∞(𝕋^d)}`, a space-only norm | `‖\|D_pH\|²‖_{L^∞(0,T;L^∞(𝕋^d))}`: in `eq:cor1` the factor leaves the time integral; the paper uses this form at line 907 | In context | Analysis of early November 2026; checked on 4 December 2026 | |
| 9 | Proof of Theorem 2.1, weak form | line 521 | "for every `φ ∈ 𝒞^∞_c(𝕋^d)`" | `φ ∈ 𝒞^∞_c(𝕋^d×(0,T))`: the integrand contains `φ_t` | In context: lines 510 to 524 read | Analysis of early November 2026; checked on 4 December 2026 | |

Rows 5 to 9 were added after the list was first written, so the table is not in the source's order. No formal statement in Lean4MFG uses the definitions of rows 7 to 9 yet; whoever formalizes them uses the readings in the Meant column.

**Recorded elsewhere and not misprints.** The record's three findings are about the mathematics: `SUPER-DIMENSION` (the lemma uses `d > 2` where the assumptions allow `d ≥ 2`), `SUPER-PRAM1-CITATION` (a citation whose estimate does not match the term) and `SUPER-A7-LOWER-BOUND` (a bound that may be unused). The draft of 18 November 2026 also records that the lemma needs `α > 0`, which its statement does not say and Assumption A4 supplies: an omitted hypothesis. The analysis counts an unreferenced equation and three commented-out labels, which are not misprints.

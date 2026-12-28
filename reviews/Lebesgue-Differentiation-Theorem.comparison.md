# Fidelity comparison: Lebesgue-Differentiation-Theorem

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source read: Evans–Gariepy 2015, Theorems 1.32–1.33, printed pp. 53–54 (PDF pp. 69–70). For every Radon measure μ on R^n and locally integrable real f, ball averages converge to f(x) for μ-almost every x. For every 1≤p<∞ and f∈Lp_loc, averages of |f−f(x)|^p tend to zero at almost every x. Averages require positive finite ball measure and defined integrals. A Lebesgue-only p=1 transcription is a restricted case. Folland is cited secondarily but is not present locally; its theorem/page claim cannot be independently checked. Citation discovery accidentally exposed one Lean-signature line in the note before this reconstruction; no production or challenge declaration had been opened.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | source | Positive Euclidean dimension, locally integrable function, AE point and r→0+ in the source. |
| NeZero d | source | Positive Euclidean dimension, locally integrable function, AE point and r→0+ in the source. |
| f | source | Positive Euclidean dimension, locally integrable function, AE point and r→0+ in the source. |
| hf | source | Positive Euclidean dimension, locally integrable function, AE point and r→0+ in the source. |
| x | source | Positive Euclidean dimension, locally integrable function, AE point and r→0+ in the source. |
| r | source | Positive Euclidean dimension, locally integrable function, AE point and r→0+ in the source. |
| Lebesgue measure and p=1 specialization | ruled | Plan.md section 7: restricted-case disclosure in Fidelity.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| y in both ball averages | source | Integrates over the ball centered at the AE point x. |

## Comparison and checks

Verdict: PASS

The note, production declaration and independent challenge agree. No project-defined structure or opaque predicate enters the statement. Coherence printed no warning or failure for this note. The source’s Radon-measure and higher-power assertions are explicitly distinguished from this Lebesgue p=1 result. For Lebesgue measure the boundary sphere has measure zero, so closed balls have the same averages as the source’s open balls. For r>0 a closed Euclidean ball has positive finite measure. Local integrability gives integrability on the compact ball, and subtracting the finite constant f(x) preserves it; thus the average is not a zero-measure or nonintegrable default. The filter is the punctured positive neighborhood of zero, so r=0 never enters. Both limits hold on the same full-measure set, by intersecting the two full-measure sets; the exceptional set may depend on f. Constants and continuous compactly supported functions give nonvacuous examples. No constant or existential quantitative witness is claimed. The Folland citation remains expressly unchecked because its book is absent; the independently checked Evans–Gariepy citation is sufficient for this statement.

Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`):

- Section 3.2, Definition 3.2.2 and Example 3.2.3, printed p. 31: Brownian motion $B_t$ is a martingale w.r.t. $\mathcal F_t$ (here $n = 1$, $x = 0$, for any filtration for which $B$ is a pre-Brownian motion).
- Chapter 3, Exercise 3.5, printed p. 38: $M_t = B_t^2 - t$ is an $\mathcal F_t$-martingale.

## Declarations

`Challenges.AnalysisBase.Stochastic.FilteredBrownianMotion` states:

1. `IsFilteredPreBrownianReal.martingale`: `Martingale B ℱ P`
2. `IsFilteredPreBrownianReal.martingale_sq_sub`: `Martingale (fun t ω ↦ B t ω ^ 2 - (t : ℝ)) ℱ P`

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `{mΩ : MeasurableSpace Ω}`, `{B : ℝ≥0 → Ω → ℝ}`, `{ℱ : Filtration ℝ≥0 mΩ}`, `{P : Measure Ω}` | source | Filtered measure space and real process $B$. |
| `hB : IsFilteredPreBrownianReal B ℱ P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion started at $0$ for `ℱ` (adapted with increments independent of the past); covers Brownian motion. |

## Conclusion and non-vacuity

- Mathlib's `Martingale` asserts strong adaptedness (equivalent to adaptedness in $\mathbb R$) and $E[M_t \mid \mathcal F_s] = M_s$ almost everywhere for $s \le t$, and implies integrability (`Martingale.integrable`), matching Definition 3.2.2 (i)–(iii) exactly.
- Both statements are non-vacuous and hold for all $t \ge 0$ (including $t = 0$).

## Note vs Lean

`vault/AnalysisBase/Stochastic/Filtered-Brownian-Motion-Martingale.md` matches both declarations and Øksendal Example 3.2.3 / Exercise 3.5 accurately.

## Verdict

Verdict: PASS.

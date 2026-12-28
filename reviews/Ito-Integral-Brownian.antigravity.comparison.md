Verdict: PASS

## Source

B. Øksendal, *Stochastic Differential Equations*, sixth edition, sixth corrected printing (`literature/books/foundations/Oksendal2003.pdf`, `MR2001996`), Section 3.1, Example 3.1.9, printed pp. 29–30:

> Assume $B_0 = 0$. Then
> $$\int_0^t B_s \, dB_s = \tfrac12 B_t^2 - \tfrac12 t.$$

## Declaration

`Challenges.AnalysisBase.Stochastic.ItoBrownianIntegral` states:

```lean
theorem itoIntegral_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (t : ℝ≥0) :
    itoIntegral B ℱ P 0 t B =ᵐ[P] fun ω ↦ B t ω ^ 2 / 2 - (t : ℝ) / 2
```

## Hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{Ω : Type*}`, `{mΩ : MeasurableSpace Ω}`, `{ℱ : Filtration ℝ≥0 mΩ}`, `{P : Measure Ω}` | source | Filtered measure space $(\Omega, \mathcal F, (\mathcal F_t), P)$. |
| `{B : ℝ≥0 → Ω → ℝ}` | source | Real Brownian motion started at $0$. |
| `hB : IsFilteredPreBrownianReal B ℱ P` | ruled (docs/SPEC_CHANGES.md, 16 Dec 2026; docs/STOCHASTIC_PLAN.md, ST1) | Real pre-Brownian motion for `ℱ` (includes $B_0 = 0$ almost surely and adaptedness). |
| `hBm : Measurable (Function.uncurry B)` | standing | Øksendal's Brownian motion from p. 15 has continuous paths and is therefore jointly measurable, which Definition 3.1.4 (i) requires for $B \in \mathcal V(0, t)$. |
| `(t : ℝ≥0)` | source | Upper limit $t \ge 0$ (including $t = 0$, where both sides are $0$ almost surely). |

## Conclusion and non-vacuity

- Under `hB` and `hBm`, $B$ lies in $\mathcal V(0, t)$ (jointly measurable, adapted, and $E\int_0^t B_s^2\,ds = t^2/2 < \infty$), so `itoIntegral B ℱ P 0 t B` is the genuine Itô integral (not fallback `0`).
- Almost-everywhere equality matches the fact that the Itô integral is defined in $L^2(P)$.

## Note vs Lean

`vault/AnalysisBase/Stochastic/Ito-Integral-Brownian.md` matches the declaration and Øksendal Example 3.1.9 accurately.

## Verdict

Verdict: PASS.

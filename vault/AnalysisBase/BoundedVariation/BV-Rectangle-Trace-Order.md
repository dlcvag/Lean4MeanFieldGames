---
type: "theorem"
title: "BV traces on a rectangle preserve inequalities near a side"
summary: "If f satisfies a Gauss–Green formula on a non-degenerate open rectangle with integrable traces and g is continuous on the closed rectangle, then g ≤ f a.e. in a strip along a side implies g ≤ trace of f a.e. on that side, and likewise f ≤ g implies trace ≤ g."
tags: ["analysis", "bounded-variation", "traces", "rectangle"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.rectangle_bv_traces_ge_of_ae_ge_near_sides", "AnalysisBase.BoundedVariation.rectangle_bv_traces_le_of_ae_le_near_sides"]
challenge: "Challenges.AnalysisBase.BoundedVariation.RectangleTraceSlices"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $\Omega = (a, b) \times (c, d)$, $f$ integrable on $\Omega$, and let $\mu_t, \mu_x, f_a, f_b, f_c, f_d$ be as in [[BV-Rectangle-Traces-Strip-Averages]] (measures concentrated on $\Omega$, integrable traces, Gauss–Green formula). Let $g$ be continuous on $[a, b] \times [c, d]$.

1. (Lower bounds.) If for some $\delta > 0$, $g \le f$ a.e. on $(a, \min(b, a + \delta)) \times (c, d)$, then $g(a, x) \le f_a(x)$ for a.e. $x \in (c, d)$. Likewise $g \le f$ a.e. on $(\max(a, b - \delta), b) \times (c, d)$ gives $g(b, \cdot) \le f_b$ a.e. on $(c, d)$; $g \le f$ a.e. on $(a, b) \times (c, \min(d, c + \delta))$ gives $g(\cdot, c) \le f_c$ a.e. on $(a, b)$; and $g \le f$ a.e. on $(a, b) \times (\max(c, d - \delta), d)$ gives $g(\cdot, d) \le f_d$ a.e. on $(a, b)$.
2. (Upper bounds.) The same with all inequalities reversed: $f \le g$ a.e. in a strip along a side gives trace $\le g$ a.e. on that side.

## Why it matters

In Proposition 3.21 of the paper, $\psi(t, x) \ge -Cx$ a.e. gives $\psi(t, 0) \ge 0$ in the sense of traces, and symmetrically $\psi(t, 1) \le 0$: that is item 1 with $g(t, x) = -Cx$ on the side $x = 0$, and item 2 on $x = 1$.

## Proof idea

By [[BV-Rectangle-Traces-Strip-Averages]], the trace is the $L^1$ limit of strip averages, so a subsequence converges a.e. The averages of $f$ over strips of width $h < \delta$ are at least the averages of $g$, and those converge to $g$ on the side by uniform continuity of $g$ on the compact rectangle.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Proposition 3.21 (`lem:temporal_trace`), `main.tex` lines 1330–1331.
2. Differences from the paper: the paper takes the trace of the inequality $\psi \ge -Cx$ without justification; the Lean proves the general principle for any continuous comparison function $g$, inequality a.e. in a strip of some width $\delta$ along the side (the $\min$ and $\max$ keep the strip inside the rectangle), and the Gauss–Green formula in place of a BV hypothesis.
3. Vacuity check: for $f(t, x) = x$ on $(0, 1)^2$ (traces $f_c = 0$, $f_d = 1$) and $g = 0$, item 1 on the side $x = c$ gives $0 \le f_c = 0$, sharp. The hypotheses are satisfiable and the conclusion is an a.e. statement about genuine traces.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.RectangleTraceSlices`

**Lean:** `AnalysisBase.BoundedVariation.rectangle_bv_traces_ge_of_ae_ge_near_sides`, in `AnalysisBase.BoundedVariation.RectangleTraceSlices`

```lean
AnalysisBase.BoundedVariation.rectangle_bv_traces_ge_of_ae_ge_near_sides {a b c d : ℝ} (hab : a < b)
  (hcd : c < d) {f g : ℝ × ℝ → ℝ} {μ_t μ_x : MeasureTheory.SignedMeasure (ℝ × ℝ)}
  {f_a f_b f_c f_d : ℝ → ℝ}
  (hf : MeasureTheory.IntegrableOn f (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume)
  (hg : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc c d))
  (hμ_t_disj :
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_t A = 0)
  (hμ_x_disj :
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_x A = 0)
  (hfa : MeasureTheory.IntegrableOn f_a (Set.Ioo c d) MeasureTheory.volume)
  (hfb : MeasureTheory.IntegrableOn f_b (Set.Ioo c d) MeasureTheory.volume)
  (hfc : MeasureTheory.IntegrableOn f_c (Set.Ioo a b) MeasureTheory.volume)
  (hfd : MeasureTheory.IntegrableOn f_d (Set.Ioo a b) MeasureTheory.volume)
  (hgreen :
    ∀ (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f z * (fderiv ℝ ζ z) (1, 0) =
            -(∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.posPart -
                  ∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.negPart) +
              ∫ (x : ℝ) in c..d, f_b x * ζ (b, x) - f_a x * ζ (a, x) ∧
          ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f z * (fderiv ℝ ζ z) (0, 1) =
            -(∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.posPart -
                  ∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.negPart) +
              ∫ (t : ℝ) in a..b, f_d t * ζ (t, d) - f_c t * ζ (t, c)) :
  ((∃ δ > 0,
        ∀ᵐ (z : ℝ × ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo a (min b (a + δ)) ×ˢ Set.Ioo c d),
          g z ≤ f z) →
      ∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo c d), g (a, x) ≤ f_a x) ∧
    ((∃ δ > 0,
          ∀ᵐ (z : ℝ × ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo (max a (b - δ)) b ×ˢ Set.Ioo c d),
            g z ≤ f z) →
        ∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo c d), g (b, x) ≤ f_b x) ∧
      ((∃ δ > 0,
            ∀ᵐ (z :
              ℝ × ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo a b ×ˢ Set.Ioo c (min d (c + δ))),
              g z ≤ f z) →
          ∀ᵐ (t : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo a b), g (t, c) ≤ f_c t) ∧
        ((∃ δ > 0,
            ∀ᵐ (z :
              ℝ × ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo a b ×ˢ Set.Ioo (max c (d - δ)) d),
              g z ≤ f z) →
          ∀ᵐ (t : ℝ) ∂MeasureTheory.volume.restrict (Set.Ioo a b), g (t, d) ≤ f_d t)
```

**Proof record:** [[BV-Rectangle-Trace-Order.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

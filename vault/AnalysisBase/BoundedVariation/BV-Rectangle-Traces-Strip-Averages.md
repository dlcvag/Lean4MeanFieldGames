---
type: "theorem"
title: "BV traces on a rectangle are L¹ limits of strip averages"
summary: "If an integrable f on a non-degenerate open rectangle satisfies a Gauss–Green formula with derivative measures concentrated on the rectangle and integrable traces, then each trace is the L¹ limit, as h → 0+, of the averages of f over the strip of width h along that side."
tags: ["analysis", "bounded-variation", "traces", "rectangle"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.rectangle_bv_traces_tendsto_strip_averages"]
challenge: "Challenges.AnalysisBase.BoundedVariation.RectangleTraceSlices"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $\Omega = (a, b) \times (c, d)$, and let $f$ be integrable on $\Omega$. Let $\mu_t, \mu_x$ be finite signed measures concentrated on $\Omega$ and $f_a, f_b$ integrable on $(c, d)$, $f_c, f_d$ integrable on $(a, b)$, satisfying the Gauss–Green formula of [[BV-Rectangle-Traces-Gauss-Green]] for $f$. Then, as $h \to 0^+$,
$$\int_c^d \Bigl|\frac1h\int_a^{a+h} f(t, x)\,dt - f_a(x)\Bigr|\,dx \to 0, \qquad \int_c^d \Bigl|\frac1h\int_{b-h}^{b} f(t, x)\,dt - f_b(x)\Bigr|\,dx \to 0,$$
$$\int_a^b \Bigl|\frac1h\int_c^{c+h} f(t, x)\,dx - f_c(t)\Bigr|\,dt \to 0, \qquad \int_a^b \Bigl|\frac1h\int_{d-h}^{d} f(t, x)\,dx - f_d(t)\Bigr|\,dt \to 0.$$

## Why it matters

It identifies the abstract trace with a concrete limit of averages, which is how one-sided information about $f$ near the boundary passes to the trace ([[BV-Rectangle-Trace-Order]]), as in the proof of Proposition 3.21 of the paper ("taking the spatial trace as $x \to 0$").

## Proof idea

Test the Gauss–Green formula with $\zeta(t, x) = \chi_h(t)\eta(x)$, where $\chi_h$ is $1$ at $t = a$, decreases linearly to $0$ at $a + h$, and vanishes after (smoothed to be $C^1$). Then $\int_c^d f_a\eta - \int_c^d \eta(x)\,\frac1h\int_a^{a+h} f(t, x)\,dt\,dx$ is bounded by $\|\eta\|_\infty\,|\mu_t|((a, a + h) \times (c, d))$, which tends to $0$ uniformly in $\|\eta\|_\infty \le 1$, giving the $L^1$ convergence by duality.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Proposition 3.21 (`lem:temporal_trace`), `main.tex` lines 1318–1332, where the trace is taken as a limit; and the standard characterization of BV traces (Evans–Gariepy, Section 5.3).
2. Differences from the paper: the paper does not state this characterization; it uses it in "Taking the spatial trace (in $BV(\Omega)$) as $x \to 0$". The Lean assumes only the Gauss–Green formula with derivative measures concentrated on $\Omega$, not that $f$ is BV. The $L^1$ distances are extended-valued (`eLpNorm … 1`), so their convergence to $0$ is a genuine statement. The inner integrals $\int_a^{a+h} f(t, x)\,dt$ are honest for a.e. $x$, since $f$ is integrable on $\Omega$ (Fubini), and a null set of $x$ does not affect the $L^1$ distance.
3. Vacuity check: for $f(t, x) = t$ on $(0, 1)^2$, the left strip average is $h/2 \to 0 = f_a$ and the right one is $1 - h/2 \to 1 = f_b$. The averages for $h$ larger than the side are irrelevant to the limit.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.RectangleTraceSlices`

**Lean:** `AnalysisBase.BoundedVariation.rectangle_bv_traces_tendsto_strip_averages`, in `AnalysisBase.BoundedVariation.RectangleTraceSlices`

```lean
AnalysisBase.BoundedVariation.rectangle_bv_traces_tendsto_strip_averages {a b c d : ℝ} (hab : a < b)
  (hcd : c < d) {f : ℝ × ℝ → ℝ} {μ_t μ_x : MeasureTheory.SignedMeasure (ℝ × ℝ)}
  {f_a f_b f_c f_d : ℝ → ℝ}
  (hf : MeasureTheory.IntegrableOn f (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume)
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
  Filter.Tendsto
      (fun h =>
        MeasureTheory.eLpNorm (fun x => (1 / h * ∫ (t : ℝ) in a..a + h, f (t, x)) - f_a x) 1
          (MeasureTheory.volume.restrict (Set.Ioo c d)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto
        (fun h =>
          MeasureTheory.eLpNorm (fun x => (1 / h * ∫ (t : ℝ) in b - h..b, f (t, x)) - f_b x) 1
            (MeasureTheory.volume.restrict (Set.Ioo c d)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto
          (fun h =>
            MeasureTheory.eLpNorm (fun t => (1 / h * ∫ (x : ℝ) in c..c + h, f (t, x)) - f_c t) 1
              (MeasureTheory.volume.restrict (Set.Ioo a b)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto
          (fun h =>
            MeasureTheory.eLpNorm (fun t => (1 / h * ∫ (x : ℝ) in d - h..d, f (t, x)) - f_d t) 1
              (MeasureTheory.volume.restrict (Set.Ioo a b)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

**Proof record:** [[BV-Rectangle-Traces-Strip-Averages.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

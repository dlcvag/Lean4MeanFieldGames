---
type: "theorem"
title: "Traces and the Gauss–Green formula for BV functions on a rectangle"
summary: "A function of bounded variation on a non-degenerate open rectangle has integrable traces on the four sides such that, for every C¹ function ζ on the plane, ∫ f ∂_iζ = -∫ ζ dD_i f plus the boundary integral of the traces against ζ on the two sides normal to e_i; the traces are unique almost everywhere."
tags: ["analysis", "bounded-variation", "traces", "gauss-green", "rectangle"]
aliases: ["Theorem 3.5 (Almadeh-Bakaryan-Gomes-Ucer)"]
lean: ["AnalysisBase.BoundedVariation.exists_rectangle_bv_traces", "AnalysisBase.BoundedVariation.rectangle_bv_traces_unique"]
challenge: "Challenges.AnalysisBase.BoundedVariation.RectangleTrace"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$ and $\Omega = (a, b) \times (c, d)$, with signed measures and their integrals as in [[BV-Rectangle-Derivatives]]. Say that $(\mu_t, \mu_x, f_a, f_b, f_c, f_d)$ satisfy the Gauss–Green formula for $f$ if for every $\zeta \in C^1(\mathbb{R}^2)$
$$\int_\Omega f\,\partial_t\zeta = -\int\zeta\,d\mu_t + \int_c^d \bigl(f_b(x)\zeta(b, x) - f_a(x)\zeta(a, x)\bigr)\,dx,$$
$$\int_\Omega f\,\partial_x\zeta = -\int\zeta\,d\mu_x + \int_a^b \bigl(f_d(t)\zeta(t, d) - f_c(t)\zeta(t, c)\bigr)\,dt.$$

1. (Existence.) Let $f$ be of [[Bounded-Variation]] on $\Omega$, and let $\mu_t, \mu_x$ be finite signed measures concentrated on $\Omega$ representing its derivatives against $C^1$ functions with compact support in $\Omega$. Then there are $f_a, f_b$ integrable on $(c, d)$ and $f_c, f_d$ integrable on $(a, b)$ such that the Gauss–Green formula holds, and all integrals in it exist for every $\zeta \in C^1(\mathbb{R}^2)$.
2. (Uniqueness.) If $(\mu_t, \mu_x, f_a, f_b, f_c, f_d)$ and $(\mu_t, \mu_x, f'_a, f'_b, f'_c, f'_d)$ both satisfy the Gauss–Green formula for $f$, with all traces integrable on their sides, then $f_a = f'_a$ and $f_b = f'_b$ a.e. on $(c, d)$, and $f_c = f'_c$, $f_d = f'_d$ a.e. on $(a, b)$.

## Why it matters

This is the paper's Theorem 3.5 on a rectangle, and the definition of the trace (Definition 3.6): $f_a, f_b$ are the traces on the sides $t = a$, $t = b$ and $f_c, f_d$ on the sides $x = c$, $x = d$. The boundary conditions of the BV solution in Proposition 3.21 are statements about these traces, and Lemma 3.8, [[Rectangle-BV-Pairing-Limit]], uses them.

## Proof idea

Existence: the trace on the side $t = a$ is the $L^1$ limit of averages of $f$ over thin strips $(a, a + h) \times (c, d)$; the strip averages form a Cauchy family in $L^1(c, d)$ because their differences are controlled by $|\mu_t|$ of thin strips, which tends to $0$. The Gauss–Green formula follows by testing with $\zeta$ times a cut-off equal to $1$ away from the side and passing to the limit. Uniqueness: subtracting the two formulas, $\int_c^d (f_b - f'_b)\zeta(b, \cdot) - (f_a - f'_a)\zeta(a, \cdot) = 0$ for all $C^1$ functions $\zeta$; choosing $\zeta(t, x) = \chi(t)\eta(x)$ with $\chi$ separating $a$ from $b$ gives $\int (f_a - f'_a)\eta = 0$ for all $\eta \in C^1$, hence $f_a = f'_a$ a.e.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Theorem 3.5 (`thm:Gauss--Green-bv`), `main.tex` lines 910–920, and Definition 3.6 (Trace), lines 924–927. The paper cites Evans–Gariepy.
2. Differences from the paper:
   - The paper's $U$ is a bounded Lipschitz open set and $\mathrm{tr}$ maps $BV(U)$ to $L^1(\partial U, \mathcal{H}^{n-1})$, bounded and linear. On a rectangle, $\partial\Omega$ is four segments, the outward normal is $\pm e_t$ or $\pm e_x$, and $\mathrm{tr} f$ is the four functions $f_a, f_b, f_c, f_d$; the boundary term $\int_{\partial U}\phi\,\nu_i\,\mathrm{tr} f\,d\mathcal{H}^1$ is the displayed sum. The four corners are $\mathcal{H}^1$-null.
   - Boundedness and linearity of the trace map are not stated; uniqueness is stated, given the derivative measures.
   - The derivative measures are hypotheses here; [[BV-Rectangle-Derivatives]] constructs them and proves them unique.
   - Test functions are $C^1(\mathbb{R}^2)$, as in the paper.
3. Vacuity check: $f(t, x) = t$ on $(0, 1)^2$ is BV with $\mu_t$ Lebesgue measure on $\Omega$, $\mu_x = 0$, and the traces are $f_a = 0$, $f_b = 1$, $f_c = f_d = t$; the formula is then the classical integration by parts ([[BV-Rectangle-Traces-C1]]). In item 2 the hypotheses are equations between the same integrals, so a junk value cannot make them hold spuriously in a way that differs between the two families.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.RectangleTrace`

**Lean:** `AnalysisBase.BoundedVariation.exists_rectangle_bv_traces`, in `AnalysisBase.BoundedVariation.RectangleTrace.Traces`

```lean
AnalysisBase.BoundedVariation.exists_rectangle_bv_traces {a b c d : ℝ} (hab : a < b) (hcd : c < d)
  {f : ℝ × ℝ → ℝ}
  (hf :
    AnalysisBase.BoundedVariation.MemBV
      ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Set.Ioo a b ×ˢ Set.Ioo c d) fun x =>
      f (x.ofLp 0, x.ofLp 1))
  {μ_t μ_x : MeasureTheory.SignedMeasure (ℝ × ℝ)}
  (hμ_t_disj :
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_t A = 0)
  (hμ_x_disj :
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_x A = 0)
  (hμ_ibp :
    ∀ (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        HasCompactSupport ζ →
          tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
            ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f z * (fderiv ℝ ζ z) (1, 0) =
                -(∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.posPart -
                    ∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
              ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f z * (fderiv ℝ ζ z) (0, 1) =
                -(∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.posPart -
                    ∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.negPart)) :
  ∃ f_a f_b f_c f_d,
    MeasureTheory.IntegrableOn f_a (Set.Ioo c d) MeasureTheory.volume ∧
      MeasureTheory.IntegrableOn f_b (Set.Ioo c d) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn f_c (Set.Ioo a b) MeasureTheory.volume ∧
          MeasureTheory.IntegrableOn f_d (Set.Ioo a b) MeasureTheory.volume ∧
            ∀ (ζ : ℝ × ℝ → ℝ),
              ContDiff ℝ 1 ζ →
                MeasureTheory.IntegrableOn (fun z => f z * (fderiv ℝ ζ z) (1, 0))
                    (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume ∧
                  MeasureTheory.IntegrableOn (fun z => f z * (fderiv ℝ ζ z) (0, 1))
                      (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume ∧
                    MeasureTheory.Integrable ζ μ_t.toJordanDecomposition.posPart ∧
                      MeasureTheory.Integrable ζ μ_t.toJordanDecomposition.negPart ∧
                        MeasureTheory.Integrable ζ μ_x.toJordanDecomposition.posPart ∧
                          MeasureTheory.Integrable ζ μ_x.toJordanDecomposition.negPart ∧
                            IntervalIntegrable (fun x => f_b x * ζ (b, x) - f_a x * ζ (a, x))
                                MeasureTheory.volume c d ∧
                              IntervalIntegrable (fun t => f_d t * ζ (t, d) - f_c t * ζ (t, c))
                                  MeasureTheory.volume a b ∧
                                ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                                      f z * (fderiv ℝ ζ z) (1, 0) =
                                    -(∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.posPart -
                                          ∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.negPart) +
                                      ∫ (x : ℝ) in c..d, f_b x * ζ (b, x) - f_a x * ζ (a, x) ∧
                                  ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                                      f z * (fderiv ℝ ζ z) (0, 1) =
                                    -(∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.posPart -
                                          ∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.negPart) +
                                      ∫ (t : ℝ) in a..b, f_d t * ζ (t, d) - f_c t * ζ (t, c)
```

**Proof record:** [[BV-Rectangle-Traces-Gauss-Green.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->

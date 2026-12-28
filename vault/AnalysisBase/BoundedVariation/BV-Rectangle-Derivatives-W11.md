---
type: "theorem"
title: "W^{1,1} functions on a rectangle are BV, with absolutely continuous derivative measures"
summary: "If f, f_t, f_x are integrable on an open rectangle and f_t, f_x are the weak partial derivatives of f, then f is of bounded variation with variation at most ∫|f_t| + ∫|f_x|, and its derivative measures are f_t dz and f_x dz restricted to the rectangle, uniquely."
tags: ["analysis", "bounded-variation", "sobolev-spaces", "rectangle"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.rectangle_bv_derivatives_of_weakDeriv"]
challenge: "Challenges.AnalysisBase.BoundedVariation.RectangleDerivative"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\Omega = (a, b) \times (c, d)$ and let $f, f_t, f_x$ be integrable on $\Omega$ with
$$\int_\Omega f\,\partial_t\zeta = -\int_\Omega f_t\,\zeta, \qquad \int_\Omega f\,\partial_x\zeta = -\int_\Omega f_x\,\zeta$$
for every $C^1$ function $\zeta$ with compact support in $\Omega$. Let $\mu_t^0$, $\mu_x^0$ be the signed measures with densities $f_t$, $f_x$ with respect to Lebesgue measure restricted to $\Omega$. Then

1. $f$ is of [[Bounded-Variation]] on $\Omega$, with variation at most $\int_\Omega |f_t| + \int_\Omega |f_x|$;
2. $\mu_t^0(A) = \int_{A \cap \Omega} f_t$ and $\mu_x^0(A) = \int_{A \cap \Omega} f_x$ for every measurable $A$, and both vanish on measurable sets disjoint from $\Omega$;
3. for every continuous $\zeta$ with compact support, $\zeta f_t$ and $\zeta f_x$ are integrable on $\Omega$, $\zeta$ is integrable for $\mu^{0\pm}_t$, $\mu^{0\pm}_x$, and $\int \zeta\,d\mu_t^0 = \int_\Omega \zeta f_t$, $\int\zeta\,d\mu_x^0 = \int_\Omega \zeta f_x$;
4. any finite signed measures $\mu_t, \mu_x$ concentrated on $\Omega$ that represent the derivatives of $f$ (as in [[BV-Rectangle-Derivatives]]) are $\mu_t^0$ and $\mu_x^0$.

## Why it matters

The regularized solutions $\psi^\varepsilon$ of the paper are $W^{1,1}_0$ functions, and Corollary 3.20 treats them as $BV$ functions whose derivative measures have densities $\psi^\varepsilon_t$, $\psi^\varepsilon_x$; this is that identification, with the variation bound that turns a $W^{1,1}$ bound into a $BV$ bound.

## Proof idea

The variation of $f$ is the supremum of $\int f\,\mathrm{div}\,\phi$ over unit test fields; integrating by parts coordinatewise gives $-\int (f_t\phi_1 + f_x\phi_2) \le \int |f_t| + |f_x|$. The density statements are properties of `withDensityᵥ`. Uniqueness is [[BV-Rectangle-Derivatives]].

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Definition 3.4 (`BV_functions`), `main.tex` lines 901–909, and Corollary 3.20 (`cor:compactness`), lines 1309–1311 ("uniformly bounded in $W^{1,1}_0(\Omega)$ and hence uniformly bounded in $BV(\Omega)$").
2. Differences from the paper:
   - The paper uses $W^{1,1} \subset BV$ without statement. The Lean's bound is $\int|f_t| + \int|f_x|$, the $\ell^1$ sum of the components, which is at least the Euclidean $\int |\nabla f|$ that equals the variation; the bound is therefore not sharp but suffices.
   - Weak derivatives are defined by integration by parts against $C^1$ functions with compact support in $\Omega$; $f$ need not have zero trace.
   - The domain is a planar open rectangle, with no assumption $a < b$, $c < d$.
3. Vacuity check: $f(t, x) = tx$ on $(0, 1)^2$ with $f_t = x$, $f_x = t$ satisfies the hypotheses, and the variation bound gives $V \le 1$. All integrals in the conclusion are proved to exist.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.RectangleDerivative`

**Lean:** `AnalysisBase.BoundedVariation.rectangle_bv_derivatives_of_weakDeriv`, in `AnalysisBase.BoundedVariation.RectangleDerivative`

```lean
AnalysisBase.BoundedVariation.rectangle_bv_derivatives_of_weakDeriv {a b c d : ℝ}
  {f f_t f_x : ℝ × ℝ → ℝ}
  (hf : MeasureTheory.IntegrableOn f (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume)
  (hft : MeasureTheory.IntegrableOn f_t (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume)
  (hfx : MeasureTheory.IntegrableOn f_x (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume)
  (hibp_t :
    ∀ (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        HasCompactSupport ζ →
          tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
            ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f z * (fderiv ℝ ζ z) (1, 0) =
              -∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f_t z * ζ z)
  (hibp_x :
    ∀ (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        HasCompactSupport ζ →
          tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
            ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f z * (fderiv ℝ ζ z) (0, 1) =
              -∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f_x z * ζ z) :
  have μ_t₀ := (MeasureTheory.volume.restrict (Set.Ioo a b ×ˢ Set.Ioo c d)).withDensityᵥ f_t;
  have μ_x₀ := (MeasureTheory.volume.restrict (Set.Ioo a b ×ˢ Set.Ioo c d)).withDensityᵥ f_x;
  (AnalysisBase.BoundedVariation.MemBV
      ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Set.Ioo a b ×ˢ Set.Ioo c d) fun x =>
      f (x.ofLp 0, x.ofLp 1)) ∧
    (AnalysisBase.BoundedVariation.variation
          ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Set.Ioo a b ×ˢ Set.Ioo c d) fun x =>
          f (x.ofLp 0, x.ofLp 1)) ≤
        (∫⁻ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, ‖f_t z‖ₑ) +
          ∫⁻ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, ‖f_x z‖ₑ ∧
      (∀ (A : Set (ℝ × ℝ)),
          MeasurableSet A → μ_t₀ A = ∫ (z : ℝ × ℝ) in A ∩ Set.Ioo a b ×ˢ Set.Ioo c d, f_t z) ∧
        (∀ (A : Set (ℝ × ℝ)),
            MeasurableSet A → μ_x₀ A = ∫ (z : ℝ × ℝ) in A ∩ Set.Ioo a b ×ˢ Set.Ioo c d, f_x z) ∧
          (∀ (A : Set (ℝ × ℝ)),
              MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_t₀ A = 0 ∧ μ_x₀ A = 0) ∧
            (∀ (ζ : ℝ × ℝ → ℝ),
                Continuous ζ →
                  HasCompactSupport ζ →
                    MeasureTheory.Integrable ζ μ_t₀.toJordanDecomposition.posPart ∧
                      MeasureTheory.Integrable ζ μ_t₀.toJordanDecomposition.negPart ∧
                        MeasureTheory.Integrable ζ μ_x₀.toJordanDecomposition.posPart ∧
                          MeasureTheory.Integrable ζ μ_x₀.toJordanDecomposition.negPart ∧
                            MeasureTheory.IntegrableOn (fun z => ζ z * f_t z)
                                (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume ∧
                              MeasureTheory.IntegrableOn (fun z => ζ z * f_x z)
                                  (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume ∧
                                ∫ (z : ℝ × ℝ), ζ z ∂μ_t₀.toJordanDecomposition.posPart -
                                      ∫ (z : ℝ × ℝ), ζ z ∂μ_t₀.toJordanDecomposition.negPart =
                                    ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, ζ z * f_t z ∧
                                  ∫ (z : ℝ × ℝ), ζ z ∂μ_x₀.toJordanDecomposition.posPart -
                                      ∫ (z : ℝ × ℝ), ζ z ∂μ_x₀.toJordanDecomposition.negPart =
                                    ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, ζ z * f_x z) ∧
              ∀ (μ_t μ_x : MeasureTheory.SignedMeasure (ℝ × ℝ)),
                (∀ (A : Set (ℝ × ℝ)),
                    MeasurableSet A →
                      Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_t A = 0 ∧ μ_x A = 0) →
                  (∀ (ζ : ℝ × ℝ → ℝ),
                      ContDiff ℝ 1 ζ →
                        HasCompactSupport ζ →
                          tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
                            ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                                  f z * (fderiv ℝ ζ z) (1, 0) =
                                -(∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.posPart -
                                    ∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
                              ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                                  f z * (fderiv ℝ ζ z) (0, 1) =
                                -(∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.posPart -
                                    ∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.negPart)) →
                    μ_t = μ_t₀ ∧ μ_x = μ_x₀
```

**Proof record:** [[BV-Rectangle-Derivatives-W11.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->

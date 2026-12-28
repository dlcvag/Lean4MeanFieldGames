---
type: "theorem"
title: "Nonnegativity of D_x f + g passes to BV limits on a rectangle"
summary: "If f_k are of bounded variation on an open rectangle with bounded variation, f_k → f in L¹, g is integrable, and each measure D_x f_k + g dz is nonnegative, then D_x f + g dz is nonnegative, as a measure and against nonnegative continuous test functions with compact support in the rectangle."
tags: ["analysis", "bounded-variation", "rectangle", "signed-measures"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.rectangle_bv_deriv_x_add_density_nonneg_of_tendsto"]
challenge: "Challenges.AnalysisBase.BoundedVariation.RectangleDerivative"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\Omega = (a, b) \times (c, d)$, with signed measures and their integrals as in [[BV-Rectangle-Derivatives]]. Suppose

* each $f_k$ is of [[Bounded-Variation]] on $\Omega$, $\sup_k V(f_k, \Omega) < \infty$, and $\|f_k - f\|_{L^1(\Omega)} \to 0$;
* $g$ is integrable on $\Omega$;
* $\mu_x^k$ is a finite signed measure concentrated on $\Omega$ representing $\partial_x f_k$, and $\nu_x$ one representing $\partial_x f$, against $C^1$ functions with compact support in $\Omega$;
* for every $k$ and every measurable $A$: $\mu_x^k(A) + \int_{A \cap \Omega} g \ge 0$.

Then for every measurable $A$, $g$ is integrable on $A \cap \Omega$ and $\nu_x(A) + \int_{A \cap \Omega} g \ge 0$; and for every nonnegative continuous $\zeta$ with compact support in $\Omega$, all integrals exist and $\int \zeta\,d\nu_x + \int_\Omega \zeta g \ge 0$.

## Why it matters

This is the last step of Corollary 3.20 of the paper: the constraint $\psi^\varepsilon_x + \varphi^0_x \ge 0$ of the admissible set $\mathcal{M}^+_0$ survives the limit as $D_x\psi + \varphi^0_x \ge 0$ in the sense of measures, here with $g = \varphi^0_x$.

## Proof idea

By [[BV-Rectangle-Derivatives-Weak-Convergence]], $\int\zeta\,d\mu_x^k \to \int\zeta\,d\nu_x$ for continuous $\zeta$ with compact support in $\Omega$; for $\zeta \ge 0$ the hypothesis gives $\int\zeta\,d\mu_x^k + \int\zeta g \ge 0$, and the limit keeps the sign. The signed measure $\nu_x + g\,dz$ restricted to $\Omega$ is then nonnegative on $C_c(\Omega)$, hence nonnegative on Borel sets, and both vanish off $\Omega$.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Corollary 3.20 (`cor:compactness`), `main.tex` lines 1305–1312, specifically lines 1309–1312.
2. Differences from the paper:
   - The paper argues "the weak-star limit of nonnegative Radon measures is nonnegative" for the sequence of solutions $\psi^\varepsilon$; the Lean states it for any $L^1$-convergent sequence with bounded variation and an integrable density $g$, and gives the conclusion both on Borel sets and against test functions.
   - The paper's hypothesis is the pointwise a.e. inequality $\psi^\varepsilon_x + \varphi^0_x \ge 0$ for $W^{1,1}$ functions; the Lean's hypothesis is the measure inequality, which follows from it by [[BV-Rectangle-Derivatives-W11]].
   - The extraction of a convergent subsequence is not part of this statement.
3. Vacuity check: $f_k = f = 0$, $\mu_x^k = \nu_x = 0$ and any integrable $g \ge 0$ satisfy the hypotheses; for $f_k = f(t, x) = x$ on $(0, 1)^2$ with $g = -1$, the hypotheses hold with equality, so the conclusion is sharp. The integrals in the conclusion are proved to exist.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.RectangleDerivative`

**Lean:** `AnalysisBase.BoundedVariation.rectangle_bv_deriv_x_add_density_nonneg_of_tendsto`, in `AnalysisBase.BoundedVariation.RectangleDerivative`

```lean
AnalysisBase.BoundedVariation.rectangle_bv_deriv_x_add_density_nonneg_of_tendsto {a b c d : ℝ}
  {f : ℕ → ℝ × ℝ → ℝ} {f_lim g : ℝ × ℝ → ℝ} {μ_x : ℕ → MeasureTheory.SignedMeasure (ℝ × ℝ)}
  {ν_x : MeasureTheory.SignedMeasure (ℝ × ℝ)}
  (hf :
    ∀ (k : ℕ),
      AnalysisBase.BoundedVariation.MemBV
        ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Set.Ioo a b ×ˢ Set.Ioo c d) fun x =>
        f k (x.ofLp 0, x.ofLp 1))
  (hvar :
    (⨆ k,
        AnalysisBase.BoundedVariation.variation
          ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Set.Ioo a b ×ˢ Set.Ioo c d) fun x =>
          f k (x.ofLp 0, x.ofLp 1)) <
      ⊤)
  (hL1 :
    Filter.Tendsto
      (fun k =>
        MeasureTheory.eLpNorm (f k - f_lim) 1
          (MeasureTheory.volume.restrict (Set.Ioo a b ×ˢ Set.Ioo c d)))
      Filter.atTop (nhds 0))
  (hg : MeasureTheory.IntegrableOn g (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume)
  (hμ_x_disj :
    ∀ (k : ℕ) (A : Set (ℝ × ℝ)),
      MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → (μ_x k) A = 0)
  (hμ_x_ibp :
    ∀ (k : ℕ) (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        HasCompactSupport ζ →
          tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
            ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f k z * (fderiv ℝ ζ z) (0, 1) =
              -(∫ (z : ℝ × ℝ), ζ z ∂(μ_x k).toJordanDecomposition.posPart -
                  ∫ (z : ℝ × ℝ), ζ z ∂(μ_x k).toJordanDecomposition.negPart))
  (hν_x_disj :
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → ν_x A = 0)
  (hν_x_ibp :
    ∀ (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        HasCompactSupport ζ →
          tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
            ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f_lim z * (fderiv ℝ ζ z) (0, 1) =
              -(∫ (z : ℝ × ℝ), ζ z ∂ν_x.toJordanDecomposition.posPart -
                  ∫ (z : ℝ × ℝ), ζ z ∂ν_x.toJordanDecomposition.negPart))
  (hnonneg :
    ∀ (k : ℕ) (A : Set (ℝ × ℝ)),
      MeasurableSet A → 0 ≤ (μ_x k) A + ∫ (z : ℝ × ℝ) in A ∩ Set.Ioo a b ×ˢ Set.Ioo c d, g z) :
  (∀ (A : Set (ℝ × ℝ)),
      MeasurableSet A →
        MeasureTheory.IntegrableOn g (A ∩ Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume ∧
          0 ≤ ν_x A + ∫ (z : ℝ × ℝ) in A ∩ Set.Ioo a b ×ˢ Set.Ioo c d, g z) ∧
    ∀ (ζ : ℝ × ℝ → ℝ),
      Continuous ζ →
        HasCompactSupport ζ →
          tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
            (∀ (z : ℝ × ℝ), 0 ≤ ζ z) →
              MeasureTheory.Integrable ζ ν_x.toJordanDecomposition.posPart ∧
                MeasureTheory.Integrable ζ ν_x.toJordanDecomposition.negPart ∧
                  MeasureTheory.IntegrableOn (fun z => ζ z * g z) (Set.Ioo a b ×ˢ Set.Ioo c d)
                      MeasureTheory.volume ∧
                    0 ≤
                      ∫ (z : ℝ × ℝ), ζ z ∂ν_x.toJordanDecomposition.posPart -
                          ∫ (z : ℝ × ℝ), ζ z ∂ν_x.toJordanDecomposition.negPart +
                        ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, ζ z * g z
```

**Proof record:** [[BV-Rectangle-Derivative-Limit-Nonneg.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->

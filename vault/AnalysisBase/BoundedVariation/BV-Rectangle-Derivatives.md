---
type: "theorem"
title: "Derivative measures of a BV function on a rectangle: existence and uniqueness"
summary: "A function of bounded variation on an open rectangle has two finite signed measures, concentrated on the rectangle and of total variation at most the variation of the function, representing its two distributional partial derivatives against compactly supported C¹ test functions; such measures are unique."
tags: ["analysis", "bounded-variation", "rectangle", "signed-measures"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.exists_rectangle_bv_derivatives", "AnalysisBase.BoundedVariation.rectangle_bv_derivatives_unique"]
challenge: "Challenges.AnalysisBase.BoundedVariation.RectangleDerivative"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\Omega = (a, b) \times (c, d)$. For a finite signed Borel measure $\mu$ on $\mathbb{R}^2$ write $\int \zeta\,d\mu = \int \zeta\,d\mu^+ - \int \zeta\,d\mu^-$ (Jordan decomposition), and say $\mu$ is concentrated on $\Omega$ if $\mu(A) = 0$ for every measurable $A$ disjoint from $\Omega$.

1. (Existence.) If $f$ is of [[Bounded-Variation]] on $\Omega$, there are finite signed measures $\mu_t, \mu_x$ concentrated on $\Omega$, with $|\mu_t|(\mathbb{R}^2) \le V(f, \Omega)$ and $|\mu_x|(\mathbb{R}^2) \le V(f, \Omega)$ where $V(f, \Omega)$ is the variation of $f$ on $\Omega$, such that for every $C^1$ function $\zeta$ with compact support in $\Omega$ the integrals below exist and
$$\int_\Omega f\,\partial_t\zeta = -\int \zeta\,d\mu_t, \qquad \int_\Omega f\,\partial_x\zeta = -\int \zeta\,d\mu_x.$$
2. (Uniqueness.) For any $f$, if $(\mu_t, \mu_x)$ and $(\mu'_t, \mu'_x)$ are pairs of finite signed measures concentrated on $\Omega$ that both satisfy these identities for all such $\zeta$, then $\mu_t = \mu'_t$ and $\mu_x = \mu'_x$.

## Why it matters

These are the measures $D_t f$, $D_x f$ of Definition 3.4 of the paper, in the two-dimensional rectangle where the paper's existence theory lives; uniqueness makes "the" derivative measure meaningful. They are the input of the trace theorem [[BV-Rectangle-Traces-Gauss-Green]] and of Lemma 3.8, [[Rectangle-BV-Pairing-Limit]].

## Proof idea

Existence comes from the library's BV derivative on `EuclideanSpace ℝ (Fin 2)` ([[BV-Derivative]]), transported to $\mathbb{R} \times \mathbb{R}$ by the measure-preserving linear equivalence, one coordinate at a time; the total variation bound is that of the vector measure's components. Uniqueness: two finite signed measures concentrated on the open set $\Omega$ that agree on $C^1_c(\Omega)$ agree on $C_c(\Omega)$ by uniform approximation, hence on all Borel sets.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Definition 3.4 (`BV_functions`), `main.tex` lines 901–909.
2. Differences from the paper:
   - The paper's $U \subset \mathbb{R}^n$ is a bounded open set; here a planar open rectangle, with no condition $a < b$, $c < d$ (for an empty rectangle both statements are trivial). The two components of the $\mathbb{R}^2$-valued Radon measure $Df$ are two finite signed measures on $\mathbb{R}^2$ concentrated on $\Omega$.
   - Test functions are $C^1$ with compact support in $\Omega$ rather than $C^\infty_c(U)$; this is a larger class, so the existence statement is stronger and the uniqueness hypothesis is stronger.
   - The paper's definition of $BV(U)$ requires $Df$ to be a Radon measure; the library's [[Bounded-Variation]] is finiteness of the variation (the supremum over unit test fields), which is equivalent. The bound $|D_i f|(\mathbb{R}^2) \le V(f, \Omega)$ is part of the conclusion.
   - BV is stated for $f$ composed with the identification of `EuclideanSpace ℝ (Fin 2)` with $\mathbb{R} \times \mathbb{R}$, on the preimage of $\Omega$.
3. Vacuity check: $f(t, x) = t$ on $(0, 1)^2$ is BV with $\mu_t$ Lebesgue measure on $\Omega$ and $\mu_x = 0$. The integrals against the measures are proved to exist; they are not junk values.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.RectangleDerivative`

**Lean:** `AnalysisBase.BoundedVariation.exists_rectangle_bv_derivatives`, in `AnalysisBase.BoundedVariation.RectangleDerivative`

```lean
AnalysisBase.BoundedVariation.exists_rectangle_bv_derivatives {a b c d : ℝ} {f : ℝ × ℝ → ℝ}
  (hf :
    AnalysisBase.BoundedVariation.MemBV
      ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Set.Ioo a b ×ˢ Set.Ioo c d) fun x =>
      f (x.ofLp 0, x.ofLp 1)) :
  ∃ μ_t μ_x,
    (∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_t A = 0) ∧
      (∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → μ_x A = 0) ∧
        (μ_t.totalVariation Set.univ ≤
            AnalysisBase.BoundedVariation.variation
              ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Set.Ioo a b ×ˢ Set.Ioo c d) fun x =>
              f (x.ofLp 0, x.ofLp 1)) ∧
          (μ_x.totalVariation Set.univ ≤
              AnalysisBase.BoundedVariation.variation
                ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Set.Ioo a b ×ˢ Set.Ioo c d) fun x =>
                f (x.ofLp 0, x.ofLp 1)) ∧
            ∀ (ζ : ℝ × ℝ → ℝ),
              ContDiff ℝ 1 ζ →
                HasCompactSupport ζ →
                  tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
                    MeasureTheory.IntegrableOn (fun z => f z * (fderiv ℝ ζ z) (1, 0))
                        (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume ∧
                      MeasureTheory.IntegrableOn (fun z => f z * (fderiv ℝ ζ z) (0, 1))
                          (Set.Ioo a b ×ˢ Set.Ioo c d) MeasureTheory.volume ∧
                        MeasureTheory.Integrable ζ μ_t.toJordanDecomposition.posPart ∧
                          MeasureTheory.Integrable ζ μ_t.toJordanDecomposition.negPart ∧
                            MeasureTheory.Integrable ζ μ_x.toJordanDecomposition.posPart ∧
                              MeasureTheory.Integrable ζ μ_x.toJordanDecomposition.negPart ∧
                                ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                                      f z * (fderiv ℝ ζ z) (1, 0) =
                                    -(∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.posPart -
                                        ∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.negPart) ∧
                                  ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d,
                                      f z * (fderiv ℝ ζ z) (0, 1) =
                                    -(∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.posPart -
                                        ∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.negPart)
```

**Proof record:** [[BV-Rectangle-Derivatives.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->

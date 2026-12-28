---
type: "theorem"
title: "Weak-star convergence of BV derivative measures on a rectangle"
summary: "If f_k are of bounded variation on an open rectangle with uniformly bounded variation and f_k → f in L¹, then f is of bounded variation and the derivative measures of f_k converge to those of f against every continuous function with compact support in the rectangle."
tags: ["analysis", "bounded-variation", "rectangle", "weak-convergence"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.rectangle_bv_derivatives_tendsto"]
challenge: "Challenges.AnalysisBase.BoundedVariation.RectangleDerivative"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $\Omega = (a, b) \times (c, d)$, with signed measures and their integrals as in [[BV-Rectangle-Derivatives]]. Suppose

* each $f_k$ is of [[Bounded-Variation]] on $\Omega$, and $\sup_k V(f_k, \Omega) < \infty$;
* $\|f_k - f\|_{L^1(\Omega)} \to 0$;
* $\mu_t^k, \mu_x^k$ are finite signed measures concentrated on $\Omega$ representing the derivatives of $f_k$, and $\nu_t, \nu_x$ are finite signed measures concentrated on $\Omega$ representing the derivatives of $f$, in the sense of [[BV-Rectangle-Derivatives]] (against $C^1$ functions with compact support in $\Omega$);
* $\zeta$ is continuous with compact support contained in $\Omega$.

Then $f$ is of bounded variation on $\Omega$, $\zeta$ is integrable for all these measures, and
$$\int \zeta\,d\mu_t^k \to \int \zeta\,d\nu_t, \qquad \int \zeta\,d\mu_x^k \to \int \zeta\,d\nu_x.$$

## Why it matters

This is the convergence $Df_{k_j} \rightharpoonup^* Df$ in Theorem 3.7 and Corollary 3.20 of the paper, once the $L^1$ limit is known: it is how the derivative constraint passes to the limit in [[BV-Rectangle-Derivative-Limit-Nonneg]].

## Proof idea

$f \in BV$ by lower semicontinuity of the variation under $L^1$ convergence. For $\zeta \in C^1_c(\Omega)$, $\int \zeta\,d\mu_t^k = -\int f_k\,\partial_t\zeta \to -\int f\,\partial_t\zeta = \int\zeta\,d\nu_t$. A continuous $\zeta$ with compact support in $\Omega$ is a uniform limit of $C^1_c(\Omega)$ functions (mollification), and the total variations of $\mu^k$ are uniformly bounded by $\sup_k V(f_k, \Omega)$, so an $\varepsilon/3$ argument concludes.

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Theorem 3.7 (`compactness`), `main.tex` lines 928–941, Corollary 3.20 (`cor:compactness`), lines 1305–1312, and the proof of Lemma 3.8 in Appendix A, lines 1502–1536.
2. Differences from the paper:
   - The paper's Theorem 3.7 extracts a subsequence and a limit from a bound in $BV$, citing Ambrosio–Fusco–Pallara. The Lean assumes the $L^1$ convergence of the whole sequence and proves the convergence of the derivative measures; the extraction of an $L^1$-convergent subsequence is not part of this statement.
   - The convergence is against continuous functions with compact support in $\Omega$ ("in the sense of measures", weak-star in $C_c(\Omega)^*$), as in the paper.
   - The domain is a planar open rectangle; the derivative measures of the limit are hypotheses, and are unique by [[BV-Rectangle-Derivatives]], which also provides them.
3. Vacuity check: $f_k = f$ constant in $k$ satisfies the hypotheses with $\mu^k = \nu$; a nontrivial example is $f_k(t, x) = t + \sin(kt)/k^2$ on $(0, 1)^2$. All integrals in the conclusion are proved to exist.
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.RectangleDerivative`

**Lean:** `AnalysisBase.BoundedVariation.rectangle_bv_derivatives_tendsto`, in `AnalysisBase.BoundedVariation.RectangleDerivative`

```lean
AnalysisBase.BoundedVariation.rectangle_bv_derivatives_tendsto {a b c d : ℝ} {f : ℕ → ℝ × ℝ → ℝ}
  {f_lim : ℝ × ℝ → ℝ} {μ_t μ_x : ℕ → MeasureTheory.SignedMeasure (ℝ × ℝ)}
  {ν_t ν_x : MeasureTheory.SignedMeasure (ℝ × ℝ)}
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
  (hμ_t_disj :
    ∀ (k : ℕ) (A : Set (ℝ × ℝ)),
      MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → (μ_t k) A = 0)
  (hμ_x_disj :
    ∀ (k : ℕ) (A : Set (ℝ × ℝ)),
      MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → (μ_x k) A = 0)
  (hμ_ibp :
    ∀ (k : ℕ) (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        HasCompactSupport ζ →
          tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
            ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f k z * (fderiv ℝ ζ z) (1, 0) =
                -(∫ (z : ℝ × ℝ), ζ z ∂(μ_t k).toJordanDecomposition.posPart -
                    ∫ (z : ℝ × ℝ), ζ z ∂(μ_t k).toJordanDecomposition.negPart) ∧
              ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f k z * (fderiv ℝ ζ z) (0, 1) =
                -(∫ (z : ℝ × ℝ), ζ z ∂(μ_x k).toJordanDecomposition.posPart -
                    ∫ (z : ℝ × ℝ), ζ z ∂(μ_x k).toJordanDecomposition.negPart))
  (hν_t_disj :
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → ν_t A = 0)
  (hν_x_disj :
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A (Set.Ioo a b ×ˢ Set.Ioo c d) → ν_x A = 0)
  (hν_ibp :
    ∀ (ζ : ℝ × ℝ → ℝ),
      ContDiff ℝ 1 ζ →
        HasCompactSupport ζ →
          tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d →
            ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f_lim z * (fderiv ℝ ζ z) (1, 0) =
                -(∫ (z : ℝ × ℝ), ζ z ∂ν_t.toJordanDecomposition.posPart -
                    ∫ (z : ℝ × ℝ), ζ z ∂ν_t.toJordanDecomposition.negPart) ∧
              ∫ (z : ℝ × ℝ) in Set.Ioo a b ×ˢ Set.Ioo c d, f_lim z * (fderiv ℝ ζ z) (0, 1) =
                -(∫ (z : ℝ × ℝ), ζ z ∂ν_x.toJordanDecomposition.posPart -
                    ∫ (z : ℝ × ℝ), ζ z ∂ν_x.toJordanDecomposition.negPart))
  {ζ : ℝ × ℝ → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
  (hζs : tsupport ζ ⊆ Set.Ioo a b ×ˢ Set.Ioo c d) :
  (AnalysisBase.BoundedVariation.MemBV
      ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Set.Ioo a b ×ˢ Set.Ioo c d) fun x =>
      f_lim (x.ofLp 0, x.ofLp 1)) ∧
    (∀ (k : ℕ),
        MeasureTheory.Integrable ζ (μ_t k).toJordanDecomposition.posPart ∧
          MeasureTheory.Integrable ζ (μ_t k).toJordanDecomposition.negPart ∧
            MeasureTheory.Integrable ζ (μ_x k).toJordanDecomposition.posPart ∧
              MeasureTheory.Integrable ζ (μ_x k).toJordanDecomposition.negPart) ∧
      MeasureTheory.Integrable ζ ν_t.toJordanDecomposition.posPart ∧
        MeasureTheory.Integrable ζ ν_t.toJordanDecomposition.negPart ∧
          MeasureTheory.Integrable ζ ν_x.toJordanDecomposition.posPart ∧
            MeasureTheory.Integrable ζ ν_x.toJordanDecomposition.negPart ∧
              Filter.Tendsto
                  (fun k =>
                    ∫ (z : ℝ × ℝ), ζ z ∂(μ_t k).toJordanDecomposition.posPart -
                      ∫ (z : ℝ × ℝ), ζ z ∂(μ_t k).toJordanDecomposition.negPart)
                  Filter.atTop
                  (nhds
                    (∫ (z : ℝ × ℝ), ζ z ∂ν_t.toJordanDecomposition.posPart -
                      ∫ (z : ℝ × ℝ), ζ z ∂ν_t.toJordanDecomposition.negPart)) ∧
                Filter.Tendsto
                  (fun k =>
                    ∫ (z : ℝ × ℝ), ζ z ∂(μ_x k).toJordanDecomposition.posPart -
                      ∫ (z : ℝ × ℝ), ζ z ∂(μ_x k).toJordanDecomposition.negPart)
                  Filter.atTop
                  (nhds
                    (∫ (z : ℝ × ℝ), ζ z ∂ν_x.toJordanDecomposition.posPart -
                      ∫ (z : ℝ × ℝ), ζ z ∂ν_x.toJordanDecomposition.negPart))
```

**Proof record:** [[BV-Rectangle-Derivatives-Weak-Convergence.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->

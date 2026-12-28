---
type: "theorem"
title: "The BV traces of a C¹ function on a rectangle are its boundary values"
summary: "A function that is C¹ on a closed non-degenerate rectangle is of bounded variation on the open rectangle, satisfies the Gauss–Green formula with derivative measures given by its partial derivatives and traces given by its boundary values, and any traces satisfying a Gauss–Green formula for it are its boundary values almost everywhere."
tags: ["analysis", "bounded-variation", "traces", "rectangle"]
aliases: []
lean: ["AnalysisBase.BoundedVariation.rectangle_bv_traces_of_contDiffOn"]
challenge: "Challenges.AnalysisBase.BoundedVariation.RectangleTrace"
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $a < b$, $c < d$, $\Omega = (a, b) \times (c, d)$, $K = [a, b] \times [c, d]$, and let $f \in C^1(K)$, with partial derivatives $\partial_t f$, $\partial_x f$ within $K$ ([[Rectangle-C1-Partial-Derivatives]]). Let $\mu_t^0$, $\mu_x^0$ be the signed measures with densities $\partial_t f$, $\partial_x f$ with respect to Lebesgue measure on $\Omega$. Then

1. $f$ is of [[Bounded-Variation]] on $\Omega$;
2. $(\mu^0_t, \mu^0_x, f(a, \cdot), f(b, \cdot), f(\cdot, c), f(\cdot, d))$ satisfy the Gauss–Green formula of [[BV-Rectangle-Traces-Gauss-Green]] for $f$;
3. if finite signed measures $\mu_t, \mu_x$ concentrated on $\Omega$ and traces $f_a, f_b$ integrable on $(c, d)$, $f_c, f_d$ integrable on $(a, b)$ satisfy the Gauss–Green formula for $f$, then $f_a = f(a, \cdot)$ and $f_b = f(b, \cdot)$ a.e. on $(c, d)$ and $f_c = f(\cdot, c)$, $f_d = f(\cdot, d)$ a.e. on $(a, b)$.

## Why it matters

The paper's BV solution is $\psi = \varphi - \varphi^0$ with the smooth reference potential $\varphi^0$; the boundary conditions are about traces, and identifying the traces of $C^1$ functions with their boundary values is what lets boundary data of smooth functions enter BV statements.

## Proof idea

Item 2 is the classical integration by parts on a rectangle ([[Rectangle-Integration-By-Parts]]), with $G = f$ and $g = \zeta$. Item 1 follows from item 2 or from [[BV-Rectangle-Derivatives-W11]]. Item 3: the derivative measures are unique ([[BV-Rectangle-Derivatives]]), so $\mu = \mu^0$, and then the traces are unique by [[BV-Rectangle-Traces-Gauss-Green]].

## Fidelity

1. Almadeh, Bakaryan, Gomes and Üçer (2026), Theorem 3.5 (`thm:Gauss--Green-bv`), `main.tex` lines 910–920, and Definition 3.6, lines 924–927; the identification is used implicitly for $\varphi^0$.
2. Differences from the paper: the paper does not state this. Here $f$ is $C^1$ on the closed rectangle, in the sense of `ContDiffOn` with derivatives within $K$. The measures in item 3 must be concentrated on $\Omega$ for uniqueness to apply.
3. Vacuity check: $f(t, x) = tx$ on $[0, 1]^2$ gives traces $f_a = 0$, $f_b = x$, $f_c = 0$, $f_d = t$; item 3 is not trivial because the hypothesis is satisfiable (by item 2).
4. Misprints: none.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.BoundedVariation.RectangleTrace`

**Lean:** `AnalysisBase.BoundedVariation.rectangle_bv_traces_of_contDiffOn`, in `AnalysisBase.BoundedVariation.RectangleTrace.Traces`

```lean
AnalysisBase.BoundedVariation.rectangle_bv_traces_of_contDiffOn {a b c d : ℝ} (hab : a < b)
  (hcd : c < d) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc a b ×ˢ Set.Icc c d)) :
  have Ω := Set.Ioo a b ×ˢ Set.Ioo c d;
  have K := Set.Icc a b ×ˢ Set.Icc c d;
  have f_t := fun z => (fderivWithin ℝ f K z) (1, 0);
  have f_x := fun z => (fderivWithin ℝ f K z) (0, 1);
  have μ_t₀ := (MeasureTheory.volume.restrict Ω).withDensityᵥ f_t;
  have μ_x₀ := (MeasureTheory.volume.restrict Ω).withDensityᵥ f_x;
  (AnalysisBase.BoundedVariation.MemBV ((fun x => (x.ofLp 0, x.ofLp 1)) ⁻¹' Ω) fun x =>
      f (x.ofLp 0, x.ofLp 1)) ∧
    (∀ (ζ : ℝ × ℝ → ℝ),
        ContDiff ℝ 1 ζ →
          ∫ (z : ℝ × ℝ) in Ω, f z * (fderiv ℝ ζ z) (1, 0) =
              -(∫ (z : ℝ × ℝ), ζ z ∂μ_t₀.toJordanDecomposition.posPart -
                    ∫ (z : ℝ × ℝ), ζ z ∂μ_t₀.toJordanDecomposition.negPart) +
                ∫ (x : ℝ) in c..d, f (b, x) * ζ (b, x) - f (a, x) * ζ (a, x) ∧
            ∫ (z : ℝ × ℝ) in Ω, f z * (fderiv ℝ ζ z) (0, 1) =
              -(∫ (z : ℝ × ℝ), ζ z ∂μ_x₀.toJordanDecomposition.posPart -
                    ∫ (z : ℝ × ℝ), ζ z ∂μ_x₀.toJordanDecomposition.negPart) +
                ∫ (t : ℝ) in a..b, f (t, d) * ζ (t, d) - f (t, c) * ζ (t, c)) ∧
      ∀ (μ_t μ_x : MeasureTheory.SignedMeasure (ℝ × ℝ)) (f_a f_b f_c f_d : ℝ → ℝ),
        (∀ (A : Set (ℝ × ℝ)), MeasurableSet A → Disjoint A Ω → μ_t A = 0 ∧ μ_x A = 0) →
          MeasureTheory.IntegrableOn f_a (Set.Ioo c d) MeasureTheory.volume →
            MeasureTheory.IntegrableOn f_b (Set.Ioo c d) MeasureTheory.volume →
              MeasureTheory.IntegrableOn f_c (Set.Ioo a b) MeasureTheory.volume →
                MeasureTheory.IntegrableOn f_d (Set.Ioo a b) MeasureTheory.volume →
                  (∀ (ζ : ℝ × ℝ → ℝ),
                      ContDiff ℝ 1 ζ →
                        ∫ (z : ℝ × ℝ) in Ω, f z * (fderiv ℝ ζ z) (1, 0) =
                            -(∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.posPart -
                                  ∫ (z : ℝ × ℝ), ζ z ∂μ_t.toJordanDecomposition.negPart) +
                              ∫ (x : ℝ) in c..d, f_b x * ζ (b, x) - f_a x * ζ (a, x) ∧
                          ∫ (z : ℝ × ℝ) in Ω, f z * (fderiv ℝ ζ z) (0, 1) =
                            -(∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.posPart -
                                  ∫ (z : ℝ × ℝ), ζ z ∂μ_x.toJordanDecomposition.negPart) +
                              ∫ (t : ℝ) in a..b, f_d t * ζ (t, d) - f_c t * ζ (t, c)) →
                    (f_a =ᵐ[MeasureTheory.volume.restrict (Set.Ioo c d)] fun x => f (a, x)) ∧
                      (f_b =ᵐ[MeasureTheory.volume.restrict (Set.Ioo c d)] fun x => f (b, x)) ∧
                        (f_c =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] fun t => f (t, c)) ∧
                          f_d =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] fun t => f (t, d)
```

**Proof record:** [[BV-Rectangle-Traces-C1.proof]]

## Lean dependencies

- [[Bounded-Variation]]
<!-- generated:end -->

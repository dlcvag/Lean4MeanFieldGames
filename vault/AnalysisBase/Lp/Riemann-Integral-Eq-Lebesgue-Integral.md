---
type: "theorem"
title: "Consistency of the Riemann and Lebesgue Integrals"
summary: "Every Riemann-integrable function on a compact interval [a, b] (a < b) is Lebesgue-integrable on [a, b] with the same integral."
tags: ["measure-theory", "integration", "riemann-integral", "lebesgue-integral"]
aliases: ["Riemann-Integral-Eq-Lebesgue-Integral", "Friedman Theorem 2.11.2"]
lean: ["AnalysisBase.Lp.integrableOn_and_integral_eq_of_riemannIntegrable"]
challenge: "Challenges.AnalysisBase.Lp.RiemannLebesgue"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $a, b \in \mathbb{R}$ with $a < b$, and let $f : \mathbb{R} \to \mathbb{R}$ be Riemann-integrable on the compact interval $[a, b]$ (formalized as the one-dimensional box integral with Riemann parameters and volume additive map on the box $[a, b]$). Then $f$ is Lebesgue-integrable on $[a, b]$, and its Riemann integral equals its Lebesgue integral:

$$\int_a^b f(x)\,dx = \int_{[a, b]} f(x)\,dx.$$

## Why it matters

Consistency between the Riemann and Lebesgue integrals ensures that classical calculus integrals on compact intervals agree with the Bochner/Lebesgue integral used throughout analysis and PDE.

## Proof idea

First prove the box-level statement on any finite-dimensional box $I$: Riemann integrability implies boundedness on $\overline{I}$ (by varying a single tag in a fine partition) and almost-everywhere continuity within $\overline{I}$ (by bounding the total volume of partition boxes meeting points of oscillation $> 1/(n+1)$). Extending $f$ by $0$ outside $\overline{I}$ produces a bounded function continuous almost everywhere on $\mathbb{R}^d$, which is Lebesgue-integrable on $\overline{I}$ and whose box integral equals its Lebesgue integral. Pulling back from the one-dimensional box on $\mathrm{Fin}\,1 \to \mathbb{R}$ along the measure-preserving equivalence to $\mathbb{R}$ gives the interval statement.

## Fidelity

- **Source:** Avner Friedman, *Foundations of Modern Analysis* (Dover, 1982), Chapter 2, Section 2.11, Theorem 2.11.2, printed p. 62.
- **Differences:** Friedman states boundedness of $f$ on $[a, b]$ explicitly because he introduces the integral via Darboux sums; for Mathlib's tagged Riemann sums (`BoxIntegral.IntegrationParams.Riemann`), Riemann integrability implies boundedness on $[a, b]$ (`isBounded_image_Icc_of_boxIntegrable_riemann`), so the redundant boundedness hypothesis is omitted. The one-dimensional interval $[a, b]$ is encoded as the `Box (Fin 1)` with `a < b`.
- **Vacuity check:** The conclusion asserts `IntegrableOn f (Icc a b) volume` alongside equality of the Riemann and Lebesgue integrals, and Riemann integrability holds by hypothesis, so neither integral can evaluate to a junk value.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.RiemannLebesgue`

**Lean:** `AnalysisBase.Lp.integrableOn_and_integral_eq_of_riemannIntegrable`, in `AnalysisBase.Lp.RiemannLebesgue`

```lean
AnalysisBase.Lp.integrableOn_and_integral_eq_of_riemannIntegrable {a b : ℝ} (hab : a < b)
  {f : ℝ → ℝ}
  (hf :
    BoxIntegral.Integrable { lower := fun x => a, upper := fun x => b, lower_lt_upper := ⋯ }
      BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0)) BoxIntegral.BoxAdditiveMap.volume) :
  MeasureTheory.IntegrableOn f (Set.Icc a b) MeasureTheory.volume ∧
    BoxIntegral.integral { lower := fun x => a, upper := fun x => b, lower_lt_upper := ⋯ }
        BoxIntegral.IntegrationParams.Riemann (fun x => f (x 0)) BoxIntegral.BoxAdditiveMap.volume =
      ∫ (x : ℝ) in Set.Icc a b, f x
```

**Proof record:** [[Riemann-Integral-Eq-Lebesgue-Integral.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Convolution Adjoint Identity"
summary: "For f ∈ L¹(ℝᵈ), g ∈ Lᵖ(ℝᵈ), and h ∈ Lᵠ(ℝᵈ) with 1/p + 1/q = 1, both (f ⋆ g) h and g (f̌ ⋆ h) are integrable and have equal integrals."
tags: ["lp-spaces", "convolution", "fubini"]
aliases: ["Convolution-Adjoint-Identity", "Brezis Proposition 4.16"]
lean: ["AnalysisBase.Lp.integral_convolution_mul"]
challenge: "Challenges.AnalysisBase.Lp.ConvolutionSupport"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$ and let $p, q \in [1, \infty]$ be Hölder conjugate exponents ($\frac{1}{p} + \frac{1}{q} = 1$). Let $f \in L^1(\mathbb{R}^d)$, $g \in L^p(\mathbb{R}^d)$, and $h \in L^q(\mathbb{R}^d)$ be real-valued functions, and let $\check{f}(y) = f(-y)$. Then both $(f \star g) h$ and $g (\check{f} \star h)$ are integrable on $\mathbb{R}^d$, and

$$\int_{\mathbb{R}^d} (f \star g)(x) \, h(x) \, dx = \int_{\mathbb{R}^d} g(x) \, (\check{f} \star h)(x) \, dx.$$

## Why it matters

This identity identifies the transpose of convolution by $f \in L^1(\mathbb{R}^d)$ as convolution by the reflection $\check{f}$, which is used throughout distributional PDE theory, mollification, and weak-formulation arguments.

## Proof idea

By Young's convolution inequality, $f \star g \in L^p(\mathbb{R}^d)$ and $\check{f} \star h \in L^q(\mathbb{R}^d)$, so Hölder's inequality gives integrability of $(f \star g) h$ and $g (\check{f} \star h)$. The same estimate applied to $\lvert f \rvert$, $\lvert g \rvert$, and $\lvert h \rvert$ shows that $(x, y) \mapsto f(x - y) g(y) h(x)$ is integrable on $\mathbb{R}^d \times \mathbb{R}^d$, and Fubini's theorem yields the equality of integrals.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 4, Section 4.4, Proposition 4.16, printed p. 105.
- **Differences:** Exact match on `EuclideanSpace ℝ (Fin d)` for all conjugate exponents `1 ≤ p, q ≤ ∞` (including `(1, ∞)` and `(∞, 1)`) via `[ENNReal.HolderConjugate p q]`.
- **Vacuity check:** Explicitly asserting `Integrable` for both `(f ⋆ g) * h` and `g * (f̌ ⋆ h)` alongside the integral equality prevents either Bochner integral from taking a degenerate zero value.

## References

- [@brezisFunctionalAnalysisSobolev2010, Proposition 4.16, p. 105] generalized: the book writes $p$ and its conjugate $p'$ and proves integrability of the integrand inside the proof; ours is on `EuclideanSpace ℝ (Fin d)`, allows all conjugate pairs including $(1, \infty)$, and states integrability of both $(f \star g)h$ and $g(\check f \star h)$ in the conclusion. Anchor: "Proposition 4.16".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ConvolutionSupport`

**Lean:** `AnalysisBase.Lp.integral_convolution_mul`, in `AnalysisBase.Lp.ConvolutionSupport`

```lean
AnalysisBase.Lp.integral_convolution_mul {d : ℕ} {p q : ENNReal} [hpq : p.HolderConjugate q]
  {f g h : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MeasureTheory.Integrable f MeasureTheory.volume)
  (hg : MeasureTheory.MemLp g p MeasureTheory.volume)
  (hh : MeasureTheory.MemLp h q MeasureTheory.volume) :
  MeasureTheory.Integrable
      (fun x =>
        MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume x * h x)
      MeasureTheory.volume ∧
    MeasureTheory.Integrable
        (fun x =>
          g x *
            MeasureTheory.convolution (fun y => f (-y)) h (ContinuousLinearMap.lsmul ℝ ℝ)
              MeasureTheory.volume x)
        MeasureTheory.volume ∧
      ∫ (x : EuclideanSpace ℝ (Fin d)),
          MeasureTheory.convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume x *
            h x =
        ∫ (x : EuclideanSpace ℝ (Fin d)),
          g x *
            MeasureTheory.convolution (fun y => f (-y)) h (ContinuousLinearMap.lsmul ℝ ℝ)
              MeasureTheory.volume x
```

**Proof record:** [[Convolution-Adjoint-Identity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

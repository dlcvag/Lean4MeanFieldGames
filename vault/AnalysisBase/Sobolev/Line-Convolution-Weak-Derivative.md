---
type: "theorem"
title: "Weak Derivative of a Convolution on $\\mathbb{R}$"
summary: "Convolving an L^1(ℝ) kernel ρ with a W^{1,p}(ℝ) function v (1 ≤ p ≤ ∞) produces a W^{1,p}(ℝ) function with weak derivative ρ ⋆ v'."
tags: ["sobolev-spaces", "convolution", "weak-derivative", "one-dimensional"]
aliases: ["Line-Convolution-Weak-Derivative", "Brezis Lemma 8.4"]
lean: ["AnalysisBase.Sobolev.line_convolution_weak_derivative"]
challenge: "Challenges.AnalysisBase.Sobolev.IntervalCharacterizations"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $p \in [1, \infty]$, let $\rho \in L^1(\mathbb{R})$, and let $v, g \in L^p(\mathbb{R})$ satisfy

$$\int_{\mathbb{R}} v(x) \varphi'(x)\,dx = -\int_{\mathbb{R}} g(x) \varphi(x)\,dx \qquad \text{for every } \varphi \in C_c^1(\mathbb{R}).$$

Then:

1. the convolutions $\rho \star v$ and $\rho \star g$ exist almost everywhere on $\mathbb{R}$;
2. $\rho \star v \in L^p(\mathbb{R})$ and $\rho \star g \in L^p(\mathbb{R})$;
3. for every $\varphi \in C_c^1(\mathbb{R})$,
   $$\int_{\mathbb{R}} (\rho \star v)(x) \varphi'(x)\,dx = -\int_{\mathbb{R}} (\rho \star g)(x) \varphi(x)\,dx.$$

## Why it matters

Commutativity of convolution with weak differentiation justifies smoothing weak solutions of PDEs by mollifiers while preserving weak derivative bounds and equations.

## Proof idea

Young's convolution inequality gives almost everywhere existence and $L^p(\mathbb{R})$ membership of $\rho \star v$ and $\rho \star g$. For any $\varphi \in C_c^1(\mathbb{R})$, Fubini's theorem (justified by Young's inequality applied to $\lvert \rho \rvert \star \lvert v \rvert$ and $\lvert \rho \rvert \star \lvert g \rvert$) rewrites $\int (\rho \star v) \varphi'$ as $\int \rho(y) \bigl(\int v(x - y) \varphi'(x)\,dx\bigr)\,dy$; shifting variables by $y$ and applying the weak derivative identity to the translated test function $\varphi_y(x) = \varphi(x + y)$ yields $-\int (\rho \star g) \varphi$.

## Fidelity

- **Source:** Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Section 8.2, Lemma 8.4, printed p. 211.
- **Differences:** Exact match on $\mathbb{R}$ for $1 \le p \le \infty$, with almost everywhere existence of both convolutions (`ConvolutionExistsAt`) asserted explicitly in the conclusion.
- **Vacuity check:** Explicitly asserting `∀ᵐ x, ConvolutionExistsAt ρ v x ...` and `∀ᵐ x, ConvolutionExistsAt ρ g x ...` alongside `MemLp` guarantees that the convolutions are genuinely defined a.e. rather than defaulting to zero.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.IntervalCharacterizations`

**Lean:** `AnalysisBase.Sobolev.line_convolution_weak_derivative`, in `AnalysisBase.Sobolev.IntervalCharacterizations`

```lean
AnalysisBase.Sobolev.line_convolution_weak_derivative {p : ENNReal} (hp : 1 ≤ p) {ρ v g : ℝ → ℝ}
  (hρ : MeasureTheory.MemLp ρ 1 MeasureTheory.volume)
  (hv : MeasureTheory.MemLp v p MeasureTheory.volume)
  (hg : MeasureTheory.MemLp g p MeasureTheory.volume)
  (hweak :
    ∀ (φ : ℝ → ℝ),
      ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ (x : ℝ), v x * deriv φ x = -∫ (x : ℝ), g x * φ x) :
  (∀ᵐ (x : ℝ),
      MeasureTheory.ConvolutionExistsAt ρ v x (ContinuousLinearMap.lsmul ℝ ℝ)
        MeasureTheory.volume) ∧
    (∀ᵐ (x : ℝ),
        MeasureTheory.ConvolutionExistsAt ρ g x (ContinuousLinearMap.lsmul ℝ ℝ)
          MeasureTheory.volume) ∧
      MeasureTheory.MemLp
          (MeasureTheory.convolution ρ v (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) p
          MeasureTheory.volume ∧
        MeasureTheory.MemLp
            (MeasureTheory.convolution ρ g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume) p
            MeasureTheory.volume ∧
          ∀ (φ : ℝ → ℝ),
            ContDiff ℝ 1 φ →
              HasCompactSupport φ →
                ∫ (x : ℝ),
                    MeasureTheory.convolution ρ v (ContinuousLinearMap.lsmul ℝ ℝ)
                        MeasureTheory.volume x *
                      deriv φ x =
                  -∫ (x : ℝ),
                      MeasureTheory.convolution ρ g (ContinuousLinearMap.lsmul ℝ ℝ)
                          MeasureTheory.volume x *
                        φ x
```

**Proof record:** [[Line-Convolution-Weak-Derivative.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

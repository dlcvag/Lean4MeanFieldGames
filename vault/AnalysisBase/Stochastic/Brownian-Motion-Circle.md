---
type: "theorem"
title: "Brownian motion on the unit circle"
summary: "For a real Brownian motion B, jointly measurable with almost every path continuous, Y = (cos B, sin B) solves dY_1 = -½Y_1 dt - Y_2 dB and dY_2 = -½Y_2 dt + Y_1 dB, each coordinate a continuous Itô process (Øksendal, Example 5.1.4, (5.1.13))."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "oksendal"]
aliases: ["Oksendal Example 5.1.4", "Oksendal (5.1.13)", "Brownian motion on the circle"]
lean: ["AnalysisBase.Stochastic.isContinuousItoProcess_brownian_circle"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotionCircle"
task: "OKSENDAL-BROWNIAN-MOTION-CIRCLE"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be a real Brownian motion for a filtration $(\mathcal F_t)$ ([[Filtered-Brownian-Motion]]), with $(t,\omega)\mapsto B_t(\omega)$ jointly measurable and almost every path continuous, and let $Y_1=\cos B$ and $Y_2=\sin B$. Then $Y=(Y_1,Y_2)$ solves
$$dY_1=-\tfrac12Y_1\,dt-Y_2\,dB_t,\qquad dY_2=-\tfrac12Y_2\,dt+Y_1\,dB_t,\qquad(5.1.13)$$
each coordinate being a continuous Itô process ([[Continuous-Ito-Process]]) with the drift and the diffusion of its equation. In matrix form, $dY=-\frac12Y\,dt+KY\,dB_t$ with $K=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$.

## Why it matters

It shows Itô's formula producing a stochastic differential equation whose solution stays on a manifold, the unit circle: the drift $-\frac12Y$ points inwards, and compensates the outward push of the noise. The book returns to this process when it studies diffusions on manifolds through their generators (Chapter 7, and Exercise 8.11).

## Proof idea

$B$ is the continuous Itô process $dB_t=0\,dt+1\,dB_t$. Itô's formula ([[Ito-Formula]], in the form of [[Continuous-Ito-Process]]) with $g(t,x)=\cos x$, for which $\partial_tg=0$, $\partial_xg=-\sin x$ and $\partial_{xx}g=-\cos x$, gives $dY_1=-\frac12\cos B\,dt-\sin B\,dB_t$, and with $g(t,x)=\sin x$ it gives $dY_2=-\frac12\sin B\,dt+\cos B\,dB_t$.

## Fidelity

Øksendal (6th edition), Example 5.1.4, printed p. 69: Itô's formula is applied to a one-dimensional Brownian motion, $X_t=B_t$, and $g(t,x)=e^{ix}=(\cos x,\sin x)\in\mathbb R^2$. The coordinates of $Y(t)=e^{iB_t}=(\cos B_t,\sin B_t)$ satisfy $dY_1(t)=-\sin(B_t)dB_t-\frac12\cos(B_t)dt$ and $dY_2(t)=\cos(B_t)dB_t-\frac12\sin(B_t)dt$, that is, $dY_1=-\frac12Y_1dt-Y_2dB_t$ and $dY_2=-\frac12Y_2dt+Y_1dB_t$ (5.1.13). The book suggests the name of Brownian motion on the unit circle for $Y=(Y_1,Y_2)$. Differences, all deliberate and to be confirmed by the owner:

- $B$ is jointly measurable with almost every path continuous, the book's convention from p. 15 on, as in [[Ito-Formula]].
- (5.1.13) is stated coordinatewise, as the book first writes it, with each coordinate a continuous Itô process against the one Brownian motion $B$. The book's "the solution" is read as "a solution": uniqueness among the solutions of Theorem 5.2.1 ([[SDE-Existence-Uniqueness]]), whose coefficients $b(y)=-\frac12y$ and $\sigma(y)=Ky$ are linear, is not stated here.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionCircle`

**Lean:** `AnalysisBase.Stochastic.isContinuousItoProcess_brownian_circle`, in `AnalysisBase.Stochastic.BrownianMotionCircle`

```lean
AnalysisBase.Stochastic.isContinuousItoProcess_brownian_circle.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω)
  {Y₁ Y₂ : NNReal → Ω → ℝ} (hY₁ : ∀ (t : NNReal) (ω : Ω), Y₁ t ω = Real.cos (B t ω))
  (hY₂ : ∀ (t : NNReal) (ω : Ω), Y₂ t ω = Real.sin (B t ω)) :
  AnalysisBase.Stochastic.IsContinuousItoProcess Y₁ (fun t ω => -(1 / 2) * Y₁ t ω)
      (fun t ω => -Y₂ t ω) B ℱ P ∧
    AnalysisBase.Stochastic.IsContinuousItoProcess Y₂ (fun t ω => -(1 / 2) * Y₂ t ω)
      (fun t ω => Y₁ t ω) B ℱ P
```

**Proof record:** [[Brownian-Motion-Circle.proof]]

## Lean dependencies

- [[Continuous-Ito-Process]]
- [[Filtered-Brownian-Motion]]
<!-- generated:end -->

---
type: "theorem"
title: "The resolvent and the generator of an Itô diffusion are inverse"
summary: "Let X be an Itô diffusion with generator A, and let α > 0. For g bounded and continuous, R_α g is bounded and continuous, is in the domain of A, and (α - A) R_α g = g. For f a C² function with compact support, R_α (α - A) f = f (Øksendal, Lemma 8.1.3 and Theorem 8.1.5)."
tags: ["analysis", "stochastic", "diffusion", "resolvent", "generator", "semigroup", "oksendal"]
aliases: ["Oksendal Lemma 8.1.3", "Oksendal Theorem 8.1.5", "resolvent of a diffusion and its generator"]
lean: ["AnalysisBase.Stochastic.continuous_diffusionResolvent", "AnalysisBase.Stochastic.diffusionResolvent_mul_sub_diffusionOperator", "AnalysisBase.Stochastic.hasGeneratorAt_diffusionResolvent"]
challenge: "Challenges.AnalysisBase.Stochastic.DiffusionResolvent"
task: "OKSENDAL-ITO-DIFFUSION-RESOLVENT-GENERATOR"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X^y$, $y\in\mathbb R^n$, be the Itô diffusions $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ started at $y$ ([[Ito-Diffusion]]), let $\alpha>0$, and let $R_\alpha$ be the resolvent operator ([[Ito-Diffusion-Resolvent]]).

1. If $g:\mathbb R^n\to\mathbb R$ is continuous and $|g|\le M$, then $R_\alpha g$ is continuous and $|R_\alpha g|\le M/\alpha$.
2. If $f\in C^2(\mathbb R^n)$ has compact support, then $R_\alpha(\alpha f-Af)=f$, where $Af=Lf$ is the right side of (7.3.3) ([[Ito-Diffusion-Generator-Formula]]).
3. If $g$ is bounded and continuous, then $R_\alpha g\in\mathcal D_A$ ([[Ito-Diffusion-Generator]]), and $A(R_\alpha g)=\alpha R_\alpha g-g$ at every point, that is, $(\alpha-A)R_\alpha g=g$.

## Why it matters

$\alpha-A$ is invertible for every $\alpha>0$, and its inverse is an average over the paths of the diffusion. So the equation $\alpha u-Au=g$ in $\mathbb R^n$ has the solution $u=R_\alpha g$ for every bounded continuous $g$, in the sense of the generator, with no condition of ellipticity.

## Proof idea

By Fubini's theorem $R_\alpha g(x)=\int_0^\infty e^{-\alpha t}E^x[g(X_t)]\,dt$.

1. For each $t$ the function $x\mapsto E^x[g(X_t)]$ is continuous ([[Ito-Diffusion-Feller-Continuity]]) and bounded by $M$, and $\int_0^\infty Me^{-\alpha t}dt=M/\alpha$. Use dominated convergence.
2. Let $u(t)=E^x[f(X_t)]$. By (8.1.1), $u'(t)=E^x[Af(X_t)]$ ([[Kolmogorov-Backward-Equation]]), so
$$R_\alpha(\alpha f-Af)(x)=\int_0^\infty e^{-\alpha t}\big(\alpha u(t)-u'(t)\big)dt=\Big[-e^{-\alpha t}u(t)\Big]_0^\infty=u(0)=f(x).$$
3. Let $U(s)=E^x[g(X_s)]$, which is continuous with $U(0)=g(x)$. By the Markov property ([[Ito-Diffusion-Markov-Property]])
$$E^x[R_\alpha g(X_r)]=\int_0^\infty e^{-\alpha t}U(r+t)\,dt=e^{\alpha r}\Big(R_\alpha g(x)-\int_0^re^{-\alpha s}U(s)\,ds\Big).$$
The derivative of the right side at $r=0$ is $\alpha R_\alpha g(x)-g(x)$.

## Fidelity

Øksendal (6th edition), Lemma 8.1.3, printed p. 143: "$R_\alpha g$ is a bounded continuous function." Theorem 8.1.5, p. 144: "a) If $f\in C_0^2(\mathbb R^n)$ then $R_\alpha(\alpha-A)f=f$ for all $\alpha>0$. b) If $g\in C_b(\mathbb R^n)$ then $R_\alpha g\in\mathcal D_A$ and $(\alpha-A)R_\alpha g=g$ for all $\alpha>0$." Differences, all deliberate and to be confirmed by the owner:

- *In 1* the bound $M/\alpha$ is part of the statement.
- *In 2* the generator of $f$ is written as $Lf$, which is $Af$ by Theorem 7.3.3.
- *In 3* the generator is the predicate `HasGeneratorAt`, at every point $x$, with the value $\alpha R_\alpha g(x)-g(x)$.
- *The family* $X^y$ is on one probability space, with one Brownian motion, as Theorem 5.2.1 gives it ([[Ito-Diffusion-Homogeneity]]).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.DiffusionResolvent`

**Lean:** `AnalysisBase.Stochastic.continuous_diffusionResolvent`, in `AnalysisBase.Stochastic.DiffusionResolvent`

```lean
AnalysisBase.Stochastic.continuous_diffusionResolvent.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin m)}
  {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  {X : EuclideanSpace ℝ (Fin n) → NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  (hX :
    ∀ (y : EuclideanSpace ℝ (Fin n)), AnalysisBase.Stochastic.IsItoDiffusion (X y) b σ 0 y B ℱ P)
  {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ}
  (hgM : ∀ (y : EuclideanSpace ℝ (Fin n)), |g y| ≤ M) {α : ℝ} (hα : 0 < α) :
  Continuous (AnalysisBase.Stochastic.diffusionResolvent X P α g) ∧
    ∀ (x : EuclideanSpace ℝ (Fin n)), |AnalysisBase.Stochastic.diffusionResolvent X P α g x| ≤ M / α
```

**Proof record:** [[Ito-Diffusion-Resolvent-Generator.proof]]

## Lean dependencies

- [[Ito-Diffusion]]
- [[Ito-Diffusion-Generator]]
- [[Ito-Diffusion-Resolvent]]
<!-- generated:end -->

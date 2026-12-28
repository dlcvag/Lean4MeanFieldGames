---
type: "theorem"
title: "Itô diffusions are Feller-continuous"
summary: "Let X be an Itô diffusion and t ≥ 0. If g is bounded and continuous, then x ↦ E^x[g(X_t)] is continuous. If g ≥ 0 is lower semicontinuous, then x ↦ E^x[g(X_t)] is lower semicontinuous (Øksendal, Lemma 8.1.4)."
tags: ["analysis", "stochastic", "diffusion", "feller", "semigroup", "lower-semicontinuous", "oksendal"]
aliases: ["Oksendal Lemma 8.1.4", "Feller continuity of Itô diffusions"]
lean: ["AnalysisBase.Stochastic.lowerSemicontinuous_lintegral_comp_of_isItoDiffusion", "AnalysisBase.Stochastic.continuous_integral_comp_apply_of_isItoDiffusion"]
challenge: "Challenges.AnalysisBase.Stochastic.FellerContinuity"
task: "OKSENDAL-ITO-DIFFUSION-FELLER-CONTINUITY"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X^y$, $y\in\mathbb R^n$, be the Itô diffusions $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ started at $y$ ([[Ito-Diffusion]]), let $t\ge0$, and let
$$u(y)=E[g(X^y_t)]=E^y[g(X_t)].$$

1. If $g:\mathbb R^n\to[0,\infty]$ is lower semicontinuous, then so is $u:\mathbb R^n\to[0,\infty]$.
2. If $g:\mathbb R^n\to\mathbb R$ is bounded and continuous, then $u$ is continuous. That is, Itô diffusions are **Feller-continuous**.

## Why it matters

By 2 the operators $Q_tg=E^\cdot[g(X_t)]$ map bounded continuous functions to bounded continuous functions. The resolvent of the diffusion then does so too ([[Ito-Diffusion-Resolvent-Generator]]). Statement 1 is used in optimal stopping (Chapter 10), where the reward is only lower semicontinuous.

## Proof idea

By the stability estimate (5.2.10), $E|X^y_t-X^x_t|^2\le C(t)\,|y-x|^2$. So if $x_k\to x$, then $X^{x_k}_t\to X^x_t$ in $L^2$.

1. Along a subsequence the convergence is almost sure. By lower semicontinuity and Fatou's lemma, $u(x)\le E[\liminf_kg(X^{x_k}_t)]\le\liminf_ku(x_k)$ along it. Every sequence that tends to $x$ has such a subsequence, so $u$ is lower semicontinuous.
2. Convergence in $L^2$ implies convergence in distribution, so $u(x_k)\to u(x)$. This is the case of one time of a result for bounded continuous functions of $X_{t_1},\dots,X_{t_k}$, which the proof of the strong Markov property uses ([[Ito-Diffusion-Strong-Markov-Property]]).

## Fidelity

Øksendal (6th edition), Lemma 8.1.4, printed p. 143: for $g$ measurable and bounded below on $\mathbb R^n$, and $t\ge0$ fixed, let $u(x)=E^x[g(X_t)]$. a) Lower semicontinuity of $g$ gives that of $u$. b) If $g$ is continuous and bounded, $u$ is continuous. The book calls the second property Feller continuity of $X_t$. Differences, all deliberate and to be confirmed by the owner:

- *In 1 the function $g$ is nonnegative*, with values in $[0,\infty]$, and $u$ is a lower Lebesgue integral. For $g\ge-C$ apply it to $g+C$: then $u+C$ is lower semicontinuous, and so is $u$, with values in $(-\infty,\infty]$. The book's $g$ is real-valued, and $u$ can be infinite.
- *The family* $X^y$ is on one probability space, with one Brownian motion, as Theorem 5.2.1 gives it ([[Ito-Diffusion-Homogeneity]]). The book does the same in its proof, and $u$ depends only on the laws.
- *The proof of 2* goes through convergence in distribution. The book applies 1 to $g$ and $-g$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.FellerContinuity`

**Lean:** `AnalysisBase.Stochastic.lowerSemicontinuous_lintegral_comp_of_isItoDiffusion`, in `AnalysisBase.Stochastic.FellerContinuity`

```lean
AnalysisBase.Stochastic.lowerSemicontinuous_lintegral_comp_of_isItoDiffusion.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin m)}
  {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  {X : EuclideanSpace ℝ (Fin n) → NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  (hX :
    ∀ (y : EuclideanSpace ℝ (Fin n)), AnalysisBase.Stochastic.IsItoDiffusion (X y) b σ 0 y B ℱ P)
  {g : EuclideanSpace ℝ (Fin n) → ENNReal} (hg : LowerSemicontinuous g) (t : NNReal) :
  LowerSemicontinuous fun x => ∫⁻ (ω : Ω), g (X x t ω) ∂P
```

**Proof record:** [[Ito-Diffusion-Feller-Continuity.proof]]

## Lean dependencies

- [[Ito-Diffusion]]
<!-- generated:end -->

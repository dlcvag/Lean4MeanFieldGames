---
type: "theorem"
title: "An L² limit of normal random vectors is normal"
summary: "If each X_k : Ω → ℝⁿ is normal (in the extended sense, possibly with singular covariance) and E|X_k − X|² → 0 for a random variable X, then X is normal (Øksendal, Theorem A.7)."
tags: ["analysis", "stochastic", "gaussian", "probability", "oksendal"]
aliases: ["Oksendal Theorem A.7", "limit of Gaussian random variables is Gaussian"]
lean: ["AnalysisBase.Stochastic.hasGaussianLaw_of_tendsto_lintegral_sq"]
challenge: "Challenges.AnalysisBase.Stochastic.GaussianLimit"
task: "OKSENDAL-GAUSSIAN-L2-LIMIT"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a probability space. Suppose that $X_k:\Omega\to\mathbb R^n$ is normal for every $k$, in the extended sense that allows a singular covariance matrix, and that $X:\Omega\to\mathbb R^n$ is a random variable with
$$E\big[|X_k-X|^2\big]\to0\qquad(k\to\infty).$$
Then $X$ is normal.

## Why it matters

Chapter 6 uses it three times. In Lemma 6.2.2 ([[Gaussian-Linear-Estimate]]) the error of the best linear estimate is an $L^2$ limit of linear combinations of a Gaussian family. In Lemma 6.2.3 the state and the observations of the linear filtering problem are $L^2$ limits of Picard iterates. In Lemma 6.2.5 the best estimate is an $L^2$ limit of linear combinations of the observations. It also shows that Itô integrals of deterministic integrands against Brownian motion are Gaussian.

## Proof idea

A normal law is one whose image under every linear functional is a real normal law, possibly degenerate (Theorem A.5), so only real-valued $X_k$ and $X$ need analysis. Then $L^2$ convergence gives convergence of the means $m_k\to m$ and of the variances $v_k\to v$. Since $|e^{iuy}-e^{iuy'}|\le|u|\,|y-y'|$, the characteristic functions $E[e^{iuX_k}]$ converge to $E[e^{iuX}]$ for each $u$. They equal $e^{ium_k-v_ku^2/2}$, so $E[e^{iuX}]=e^{ium-vu^2/2}$, the characteristic function of $N(m,v)$, and the characteristic function determines the law (Theorem A.3).

## Fidelity

Øksendal (6th edition), Appendix A, Theorem A.7, printed p. 317: a limit in $L^2(\Omega)$ of normal $X_k:\Omega\to\mathbb R^n$, that is, an $X$ with $E[|X_k-X|^2]\to0$ as $k\to\infty$, is normal. Differences, to be confirmed by the owner:

- "Normal" is Mathlib's `HasGaussianLaw`: the law of $X$ is a Gaussian measure, whose image under every continuous linear functional is a real Gaussian `gaussianReal m v`, where the variance $v\ge0$ may be $0$. By Theorems A.4 and A.5 this is the book's extended sense (A.8), adopted "from now on" on p. 316.
- $\mathbb R^n$ is `EuclideanSpace ℝ (Fin n)`, and $|\cdot|$ its Euclidean norm.
- $X$ is assumed almost everywhere measurable, which "$X_k\to X$ in $L^2(\Omega)$" presupposes. Without it the statement would be false: $E[|X_k-X|^2]$ is the lower integral `∫⁻ ω, ‖X k ω - X ω‖ₑ ^ 2 ∂P` in $[0,\infty]$, and for $X_k=0$ and $X$ the indicator of a set of inner measure $0$ and outer measure $1$ it is $0$, while $X$ has no law.
- The book's proof also identifies the mean and the covariance matrix of $X$ as the limits of those of $X_k$. The statement keeps only the conclusion of the theorem.
- This theorem is in Appendix A and isn't a row of the inventory. It has a challenge because Lemmas 6.2.2, 6.2.3 and 6.2.5 rest on it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.GaussianLimit`

**Lean:** `AnalysisBase.Stochastic.hasGaussianLaw_of_tendsto_lintegral_sq`, in `AnalysisBase.Stochastic.GaussianLimit`

```lean
AnalysisBase.Stochastic.hasGaussianLaw_of_tendsto_lintegral_sq.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {n : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {Xlim : Ω → EuclideanSpace ℝ (Fin n)}
  (hX : ∀ (k : ℕ), ProbabilityTheory.HasGaussianLaw (X k) P) (hXlim : AEMeasurable Xlim P)
  (hlim : Filter.Tendsto (fun k => ∫⁻ (ω : Ω), ‖X k ω - Xlim ω‖ₑ ^ 2 ∂P) Filter.atTop (nhds 0)) :
  ProbabilityTheory.HasGaussianLaw Xlim P
```

**Proof record:** [[Gaussian-L2-Limit.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Dynkin's formula"
summary: "If X is the Itô diffusion dX = b(X) dt + σ(X) dB started at x, f is C² with compact support and τ is a stopping time with finite expectation, then E[f(X_τ)] = f(x) + E ∫_0^τ A f(X_s) ds, where A is the generator of X. If τ is the first exit time from a bounded set, with finite expectation, this holds for every C² function f (Øksendal, Theorem 7.4.1 and Remark (i))."
tags: ["analysis", "stochastic", "stochastic-differential-equation", "diffusion", "generator", "stopping-time", "first-exit-time", "oksendal"]
aliases: ["Oksendal Theorem 7.4.1", "Oksendal (7.4.1)", "Dynkin formula", "Dynkin's formula for a diffusion"]
lean: ["AnalysisBase.Stochastic.integral_comp_stoppedValue_eq_of_isItoDiffusion", "AnalysisBase.Stochastic.integral_comp_firstExitTime_eq_of_isBounded"]
challenge: "Challenges.AnalysisBase.Stochastic.DynkinFormula"
task: "OKSENDAL-DYNKIN-FORMULA"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X$ be the Itô diffusion $dX_t=b(X_t)\,dt+\sigma(X_t)\,dB_t$ in $\mathbb R^n$ started at $x$ at time $0$ ([[Ito-Diffusion]]), for a Brownian motion $B$ and a filtration $(\mathcal F_t)$. For a $C^2$ function $f$ let
$$Lf(y)=\sum_ib_i(y)\frac{\partial f}{\partial x_i}(y)+\frac12\sum_{i,j}(\sigma\sigma^T)_{ij}(y)\frac{\partial^2f}{\partial x_i\partial x_j}(y),$$
which is $Af(y)$ for $f\in C_0^2(\mathbb R^n)$ ([[Ito-Diffusion-Generator-Formula]]).

1. **Theorem 7.4.1 (Dynkin's formula).** Let $f\in C_0^2(\mathbb R^n)$, and let $\tau$ be a stopping time with $E[\tau]\lt\infty$. Then
$$E[f(X_\tau)]=f(x)+E\Big[\int_0^\tau Lf(X_s)\,ds\Big].\qquad(7.4.1)$$
2. **Remark (i).** Let $G\subseteq\mathbb R^n$ be a bounded Borel set, and let $\tau_G=\inf\{t>0\,;\,X_t\notin G\}$ ([[First-Exit-Time]]). If $E[\tau_G]\lt\infty$, then (7.4.1) holds with $\tau=\tau_G$ for every $f\in C^2(\mathbb R^n)$.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]]. The generator $A$ is that of [[Ito-Diffusion-Generator]].

## Why it matters

The formula turns a solution of a differential equation $Lf=g$ into expectations along the diffusion. It gives expected exit times and hitting probabilities (Example 7.4.2, [[Brownian-Motion-Ball]]), the characteristic operator (Section 7.5), Kolmogorov's backward equation (Section 8.1) and the uniqueness and the representation of solutions of the Dirichlet problem (Chapter 9).

## Proof idea

1. *Theorem.* The diffusion is an Itô process with $u=b(X)$ and $v=\sigma(X)$. The functions $b$ and $\sigma$ are continuous, so they are bounded on the compact support of $f$. Lemma 7.3.2 ([[Ito-Diffusion-Generator-Formula]]) is then the claim.
2. *A set that the diffusion does not leave.* Let $K$ be compact, let $f$ be $C^2$ on an open set that contains $K$, and let $X_s\in K$ for every $s\le\tau$, almost surely. With a smooth cut-off there is $g\in C_0^2(\mathbb R^n)$ that agrees with $f$ near $K$. The two sides of (7.4.1) are the same for $f$ and for $g$, since $Lf(y)$ depends only on $f$ near $y$.
3. *Remark (i).* The path is continuous, so it is in $K=\overline G\cup\{x\}$ up to the time $\tau_G$.
4. *Is $\tau_G$ a stopping time?* Only up to null sets, if the filtration is not assumed to be right-continuous and to contain the null sets: $\{\tau_G\lt t\}$ agrees with an event of $\mathcal F_t$ up to a null set. The proof of Lemma 7.3.2 uses no more than that, so the formula holds for such random times too.

## Fidelity

Øksendal (6th edition), Theorem 7.4.1, printed p. 127: "Let $f\in C_0^2(\mathbb R^n)$. Suppose $\tau$ is a stopping time, $E^x[\tau]\lt\infty$. Then $E^x[f(X_\tau)]=f(x)+E^x\big[\int_0^\tau Af(X_s)ds\big]$. (7.4.1)" Remark (i) after it: when $\tau$ is the exit time from a bounded set and $E^x[\tau]\lt\infty$, (7.4.1) needs only $f\in C^2$. Differences, all deliberate and to be confirmed by the owner:

- *$Af$ is written as $Lf$*, the right side of (7.3.3). For $f\in C_0^2$ they are equal by Theorem 7.3.3. In Remark (i), $f$ need not be in the domain of $A$, and $Lf$ is what the book's formula means there.
- *The filtration* is any one for which $B$ is a Brownian motion and $X$ is adapted.
- *The expectation $E^x$* is the expectation on the space where the diffusion started at $x$ lives.
- *$E[\tau]\lt\infty$* is the lower Lebesgue integral of $\tau$, with values in $[0,\infty]$. The integral over $[0,\tau]$ is the integral against `timeVolume 0 (τ ω).untopA`, where `untopA` reads $\tau(\omega)$ as a number, with an arbitrary value on the null event where $\tau=\infty$.
- *In Remark (i)* the bounded set is a Borel set, and the starting point $x$ need not be in it. If $x$ is outside $\overline G$, then $\tau_G=0$ almost surely and the formula reads $f(x)=f(x)$. No completeness or right-continuity of the filtration is assumed.
- Remark (ii) only cites a more general version by Dynkin, and is not formalized.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.DynkinFormula`

**Lean:** `AnalysisBase.Stochastic.integral_comp_stoppedValue_eq_of_isItoDiffusion`, in `AnalysisBase.Stochastic.DynkinFormula`

```lean
AnalysisBase.Stochastic.integral_comp_stoppedValue_eq_of_isItoDiffusion.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin m)}
  {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  {x : EuclideanSpace ℝ (Fin n)} {X : NNReal → Ω → EuclideanSpace ℝ (Fin n)}
  (hX : AnalysisBase.Stochastic.IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {τ : Ω → WithTop NNReal}
  (hτ : MeasureTheory.IsStoppingTime ℱ τ) (hτi : ∫⁻ (ω : Ω), τ ω ∂P < ⊤) :
  ∫ (ω : Ω), f (MeasureTheory.stoppedValue X τ ω) ∂P =
    f x +
      ∫ (ω : Ω),
        ∫ (s : NNReal),
          AnalysisBase.Stochastic.diffusionOperator b σ f
            (X s ω) ∂AnalysisBase.Stochastic.timeVolume 0 (τ ω).untopA ∂P
```

**Proof record:** [[Dynkin-Formula.proof]]

## Lean dependencies

- [[First-Exit-Time]]
- [[Ito-Class]]
- [[Ito-Diffusion]]
- [[Ito-Diffusion-Generator]]
<!-- generated:end -->

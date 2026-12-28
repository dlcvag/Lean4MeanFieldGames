---
type: "theorem"
title: "Brownian motion has a continuous version"
summary: "An n-dimensional pre-Brownian motion started at x with measurable values has a version with measurable values and every path continuous, and that version is a Brownian motion started at x."
tags: ["analysis", "stochastic", "brownian-motion", "kolmogorov", "oksendal"]
aliases: ["Oksendal p. 15 continuous version", "Continuous version of Brownian motion"]
lean: ["AnalysisBase.Stochastic.IsPreBrownianMotion.exists_continuous_version"]
challenge: "Challenges.AnalysisBase.Stochastic.KolmogorovContinuity"
task: "OKSENDAL-BROWNIAN-MOTION-CONTINUOUS-VERSION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space, $n\in\mathbb N$, $x\in\mathbb R^n$, and let $B$ be an $n$-dimensional pre-Brownian motion started at $x$ under $P$ ([[Brownian-Motion]]), with each $B_t$ measurable. Then there is a process $Y$ with values in $\mathbb R^n$, each $Y_t$ measurable and every path $t\mapsto Y_t(\omega)$ continuous, such that $P(Y_t=B_t)=1$ for every $t\ge0$, and $Y$ is a Brownian motion started at $x$.

## Why it matters

From p. 15 on, Øksendal assumes that Brownian motion is a continuous version. This note shows that the assumption costs nothing: any process with the laws of Brownian motion can be replaced by one with continuous paths, without changing any $B_t$ outside a null set. The hypotheses of continuous paths that the theorems on the Itô integral put on $B$, as in [[Ito-Integral-Continuous-Version]] and [[Ito-Formula]], can therefore be met by every pre-Brownian motion with measurable values, not only by the one that [[Brownian-Motion-Existence]] constructs.

## Proof idea

By [[Brownian-Motion-Fourth-Moment]], $E|B_t-B_s|^4=n(n+2)|t-s|^2$, so $B$ meets Kolmogorov's condition (2.2.13) on every $[0,T]$ with $\alpha=4$, $\beta=1$ and $D=n(n+2)+1$. [[Kolmogorov-Continuity-Theorem]] gives a continuous version $Y$. A version has the same finite-dimensional laws: the coordinates of $Y-x$ are real pre-Brownian motions, by Mathlib's `IsPreBrownianReal.congr`, and the joint law of the coordinate paths, a measure on a product of copies of $\mathbb R^{[0,\infty)}$, is determined by its finite-dimensional projections, at which $Y$ and $B$ agree almost surely, so the independence of the coordinate paths carries over. With every path continuous, $Y$ is a Brownian motion.

## Fidelity

Øksendal (6th edition), printed p. 15: the bound (2.2.13) holds for Brownian motion with $\alpha=4$, $D=n(n+2)$ and $\beta=1$, so Kolmogorov's theorem gives a continuous version, and the book works with such a version from there on. Differences, all deliberate:

- The hypothesis is a pre-Brownian motion, the laws of Definition 2.2.1 without continuity, in the coordinate form of [[Brownian-Motion]]; each $B_t$ is measurable, the book's convention for random variables. That $P$ is a probability measure follows.
- The conclusion says that the version is again a Brownian motion started at $x$, which the book uses when it assumes "that $B_t$ is such a continuous version"; its remark after Definition 2.2.2 says that a version has the same finite-dimensional distributions.
- (2.2.13) asks $D>0$, and $n(n+2)=0$ when $n=0$, so the proof uses $D=n(n+2)+1$.
- Every path of the version is continuous, more than the almost every path of `IsBrownianMotion`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.KolmogorovContinuity`

**Lean:** `AnalysisBase.Stochastic.IsPreBrownianMotion.exists_continuous_version`, in `AnalysisBase.Stochastic.KolmogorovContinuity`

```lean
AnalysisBase.Stochastic.IsPreBrownianMotion.exists_continuous_version.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} {n : ℕ}
  {B : NNReal → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
  (hB : AnalysisBase.Stochastic.IsPreBrownianMotion B x P)
  (hBm : ∀ (t : NNReal), Measurable (B t)) :
  ∃ Y,
    (∀ (t : NNReal), Measurable (Y t)) ∧
      (∀ (ω : Ω), Continuous fun t => Y t ω) ∧
        (∀ (t : NNReal), Y t =ᵐ[P] B t) ∧ AnalysisBase.Stochastic.IsBrownianMotion Y x P
```

**Proof record:** [[Brownian-Motion-Continuous-Version.proof]]

## Lean dependencies

- [[Brownian-Motion]]
<!-- generated:end -->

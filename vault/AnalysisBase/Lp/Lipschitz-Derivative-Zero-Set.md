---
type: "theorem"
title: "Zero derivative of a locally Lipschitz map on its zero set"
summary: "A locally Lipschitz map between Euclidean spaces is Fréchet differentiable with derivative zero almost everywhere on its zero level set."
tags: ["analysis", "lp-spaces", "lipschitz", "differentiability"]
aliases: []
lean: ["AnalysisBase.Lp.ae_hasFDerivAt_zero_of_locallyLipschitz"]
challenge: "Challenges.AnalysisBase.Lp.LipschitzLevelSets"
sources: ["evansgariepy2015"]
authored_by: ["antigravity"]
---

## Statement

Let $n, m \ge 0$ be integers, and let $f : \mathbb{R}^n \to \mathbb{R}^m$ be locally Lipschitz continuous.
Let $Z := \{ x \in \mathbb{R}^n : f(x) = 0 \}$.
Then for $\mathcal{L}^n$-almost every $x \in Z$ (with respect to Lebesgue measure restricted to $Z$), $f$ is Fréchet differentiable at $x$ with Fréchet derivative equal to the zero linear map $0 : \mathbb{R}^n \to \mathbb{R}^m$.

## Why it matters

This locality property implies that two locally Lipschitz functions (and by extension Sobolev functions) that agree on a measurable set have the same derivative almost everywhere on that set, which is fundamental for the chain rule, truncation, and obstacle problems.

## Proof idea

By Rademacher's theorem on a countable cover of $\mathbb{R}^n$ by open Lipschitz neighborhoods, $f$ is Fréchet differentiable at $\mathcal{L}^n$-almost every point. By the Lebesgue density theorem (Besicovitch), $\mathcal{L}^n$-almost every $x \in Z$ is a density-one point of $Z$. At any point $x \in Z$ where $f$ is differentiable with derivative $L$ and $Z$ has density one, if $L u \ne 0$ for some $u$, then every sufficiently small rescaled neighborhood $x + r B(u, \delta)$ meets $Z$, contradicting the first-order Taylor expansion of $f$ at $x$. Hence $L = 0$.

## Fidelity

Evans–Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §3.1.2, Theorem 3.3(i), printed p. 107.

Theorem 3.3(i) states that if $f : \mathbb{R}^n \to \mathbb{R}^m$ is locally Lipschitz (meaning Lipschitz on every compact subset of $\mathbb{R}^n$, Definition 3.1(iii)), then $Df = 0$ $\mathcal{L}^n$-a.e. on $\{f = 0\}$. On the proper metric space $\mathbb{R}^n$, Mathlib's `LocallyLipschitz f` (Lipschitz on a neighborhood of each point) is equivalent to being Lipschitz on every compact set. Part (ii) of Theorem 3.3 is not included in this declaration.

Vacuity check: the conclusion uses `HasFDerivAt f 0 x` rather than `fderiv ℝ f x = 0`, so genuine Fréchet differentiability at $x$ is asserted (preventing `fderiv` from silently defaulting to $0$ at non-differentiable points). The zero set $Z$ is closed (since $f$ is continuous), hence Borel measurable, and `volume.restrict Z` is the genuine restriction of Lebesgue measure to $Z$. Dimensions $n = 0$ and $m = 0$ are also covered and valid. No project-specific definition enters the statement.

## References

- [@evansgariepy2015, Theorem 3.3(i), p. 107] exact: stated there as here, with the conclusion as `HasFDerivAt f 0 x` for almost every $x$ in the zero set, and local Lipschitz continuity as Mathlib's `LocallyLipschitz`, equivalent on $\mathbb{R}^n$ to Lipschitz on each compact set. Anchor: "Differentiability on level sets".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.LipschitzLevelSets`

**Lean:** `AnalysisBase.Lp.ae_hasFDerivAt_zero_of_locallyLipschitz`, in `AnalysisBase.Lp.LipschitzLevelSets`

```lean
AnalysisBase.Lp.ae_hasFDerivAt_zero_of_locallyLipschitz {n m : ℕ}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : LocallyLipschitz f) :
  ∀ᵐ (x : EuclideanSpace ℝ (Fin n)) ∂MeasureTheory.volume.restrict {x | f x = 0}, HasFDerivAt f 0 x
```

**Proof record:** [[Lipschitz-Derivative-Zero-Set.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Quantitative Hahn-Banach Separation at Positive Distance from a Subspace"
summary: "Given a linear subspace Y of a normed space E and a point x_0 at positive distance d from Y, there exists a continuous linear functional f vanishing on Y with f(x_0) = 1 and ||f|| = 1 / d."
tags: ["analysis", "functional-analysis", "hahn-banach"]
aliases: ["Friedman Theorem 4.8.3"]
lean: ["AnalysisBase.FunctionalAnalysis.exists_dual_apply_eq_one_norm_eq_inv_infDist"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.BanachComplements"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, let $E$ be a normed vector space over $\mathbb{K}$, let $Y \subseteq E$ be a $\mathbb{K}$-linear subspace, and let $x_0 \in E$ satisfy

$$d = \operatorname{dist}(x_0, Y) = \inf_{y \in Y} \|x_0 - y\| > 0.$$

Then there exists a continuous linear functional $f \in E^*$ such that $f(x_0) = 1$, $\|f\|_{E^*} = 1 / d$, and $f(y) = 0$ for all $y \in Y$.

## Why it matters

This quantitative form of Hahn–Banach gives exact dual norm control ($1 / \operatorname{dist}(x_0, Y)$) for a separating functional, which is used in distance formulas, duality of quotient norms, and approximation theory.

## Proof idea

In the quotient seminormed space $E / Y$, the coset $q = [x_0]$ has norm $d > 0$. By Hahn–Banach (`exists_dual_vector`), pick $g \in (E / Y)^*$ with $\|g\| = 1$ and $g(q) = d$. Pulling back $d^{-1} g$ along the quotient projection yields $f \in E^*$ vanishing on $Y$ with $f(x_0) = 1$ and $\|f\| \le 1 / d$; testing $f$ on $x_0 - y$ for $y \in Y$ with $\|x_0 - y\| \to d$ gives the reverse bound $1 \le \|f\| d$.

## Fidelity

This is Friedman (1982), *Foundations of Modern Analysis*, Theorem 4.8.3, printed p. 152 (key `friedmanFoundationsModernAnalysis1982` in `bibliography/proposed.bib`). Neither completeness of $E$ nor closedness of $Y$ is assumed. Vacuity check: $Y$ contains $0$, so `(Y : Set E)` is nonempty and `Metric.infDist x₀ (Y : Set E)` is the true distance, and `hd : 0 < Metric.infDist x₀ (Y : Set E)` guarantees $1 / d$ never divides by zero.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.BanachComplements`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_dual_apply_eq_one_norm_eq_inv_infDist`, in `AnalysisBase.FunctionalAnalysis.BanachComplements`

```lean
AnalysisBase.FunctionalAnalysis.exists_dual_apply_eq_one_norm_eq_inv_infDist.{u_1, u_2}
  {𝕜 : Type u_1} {E : Type u_2} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (Y : Submodule 𝕜 E) {x₀ : E} (hd : 0 < Metric.infDist x₀ ↑Y) :
  ∃ f, f x₀ = 1 ∧ ‖f‖ = 1 / Metric.infDist x₀ ↑Y ∧ ∀ y ∈ Y, f y = 0
```

**Proof record:** [[Hahn-Banach-Distance-To-Subspace.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

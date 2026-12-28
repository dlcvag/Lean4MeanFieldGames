---
type: "definition"
title: "Canonical inclusion into the double dual"
summary: "Canonical continuous linear evaluation map from a normed space into its strong bidual."
tags: ["analysis", "functional-analysis", "lp"]
aliases: []
lean: ["NormedSpace.inclusionInDoubleDual"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $\mathbb{K}$ be a nontrivially normed field and let $E$ be a seminormed $\mathbb{K}$-vector space. The canonical bidual inclusion (*NormedSpace.inclusionInDoubleDual* $\mathbb{K}\; E$) is the continuous $\mathbb{K}$-linear map
$$
J_E : E \to E'', \qquad J_E(x)(\varphi) = \varphi(x) \quad \text{for all } x \in E \text{ and } \varphi \in E',
$$
where $E' = \mathcal{L}(E, \mathbb{K})$ is the [[Mathlib-Strong-Dual|strong dual]] of $E$ and $E'' = \mathcal{L}(E', \mathbb{K})$ is the strong double dual.

## Why it matters

Used in [[Lp-Reflexive]] and [[Lp-Reflexive-Sigma-Finite]] to state the reflexivity of $L^p(\alpha, \mu; \mathbb{R})$ for $1 < p < \infty$ as the surjectivity of `NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ p μ)`.

## Behaviour

- Defined on any `SeminormedAddCommGroup E` with operator norm $\|J_E\| \le 1$; when $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`RCLike 𝕜`) and $E$ is a normed space, the Hahn–Banach theorem implies that $J_E$ is a linear isometry (`‖J_E x‖ = ‖x‖`).
- Surjectivity of `inclusionInDoubleDual ℝ E` on a real normed space $E$ forces $E$ to be complete because $E''$ is always complete.

## Fidelity

Matches the standard canonical evaluation map $J : E \to E^{**}$ used to define reflexive Banach spaces ($J(E) = E^{**}$).

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `NormedSpace.inclusionInDoubleDual`, in `Mathlib.Analysis.Normed.Module.DoubleDual`

```lean
NormedSpace.inclusionInDoubleDual.{u_1, u_2} (𝕜 : Type u_1) [NontriviallyNormedField 𝕜]
  (E : Type u_2) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
  E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)
```

## Lean dependencies

None with notes.
<!-- generated:end -->

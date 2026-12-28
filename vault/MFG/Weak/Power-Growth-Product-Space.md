---
type: "definition"
title: "The product space and cone of the power-growth formulation"
summary: "X is L^{beta-bar} times W^{1,gamma-bar} of the torus with the maximum norm, K its cone of nonnegative densities, and the fixed coordinate representatives of the density, the value function and its weak gradient."
tags: ["mfg", "power-growth", "variational-inequality", "sobolev-spaces"]
aliases: []
lean: ["MFG.Weak.PowerGrowth.X", "MFG.Weak.PowerGrowth.K", "MFG.Weak.PowerGrowth.densityRep", "MFG.Weak.PowerGrowth.valueRep", "MFG.Weak.PowerGrowth.gradientRep"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $H$, $D_pH$ carry a [[Power-Growth-Hypothesis|simple power-growth structure]] with exponents $\alpha > 1$ and $\beta > 0$, and let $\bar\beta = \beta + 1$ and $\bar\gamma = \alpha(\beta + 1)/\beta$ be its [[Power-Growth-Exponents|exponents]]. The space is
$$
X = L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d),
$$
where $\mathbb{T}^d$ carries its normalized Haar measure ([[Torus-Measure]]), $W^{1,\bar\gamma}(\mathbb{T}^d)$ is the [[Torus-Sobolev-Space]], and $X$ has the product norm $\|(m, u)\|_X = \max(\|m\|_{L^{\bar\beta}}, \|u\|_{W^{1,\bar\gamma}})$. Only the exponents of the structure enter. The cone is $K = \{(m, u) \in X : m \ge 0 \text{ almost everywhere}\}$.

For $w = (m, u) \in X$, the representatives on coordinate space ([[Power-Growth-Coordinate-Setting]]) are the functions on $\mathbb{R}^d$ obtained by composing a fixed representative of each class with the quotient map $\mathbb{R}^d \to \mathbb{T}^d$, $x \mapsto x \bmod \mathbb{Z}^d$: the density representative of $m$, the value representative of $u$, and the gradient representative, whose $i$th component is the representative of the $i$th weak derivative of $u$. The fixed representative of a class is the one Lean's construction of $L^p$ chooses; any two choices agree almost everywhere.

## Why it matters

$X$ and $K$ are the space and constraint of the variational inequality that encodes the stationary mean-field game under power growth, and the representatives are how the mean-field game operator ([[Power-Growth-MFG-Operator]]) evaluates $H$ and $D_pH$ at a pair. The uniform estimates [[Uniform-Estimates-Split-Constant]] and [[Uniform-Estimates-Split-Constant-Regularizer]] bound solutions in the norm of $X$.

## Behaviour

`MFG.Weak.PowerGrowth.reflexive_X`, `convex_K`, `isClosed_K` and `nonempty_K` give that $X$ is reflexive and $K$ is a nonempty closed convex set. `periodic_densityRep`, `memLp_densityRep`, `eLpNorm_densityRep` and their value and gradient versions show that the representatives are periodic, have the right integrability on $Q = [0,1)^d$, and have the norms of the classes; `hasWeakDeriv_valueRep` shows that the gradient representative is the weak gradient of the value representative against smooth periodic tests. All are in `MFG.Weak.PowerGrowthSpace`.

Vacuity check: the representatives are defined for every class, with no integrability assumption; the theorems above give their meaning. The instances `densityExponentFact` and `gradientExponentFact` record $\bar\beta, \bar\gamma \ge 1$, so the spaces are normed.

## Fidelity

- **Source:** Ferreira–Gomes–Ucer (2025), the space $L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ and the set $\mathcal{K}$ of pairs with nonnegative density, in the proof of the simple power-growth theorem (around equation `defAepsi`, lines 905–930 of the revised source).
- The paper uses Lebesgue measure on $\mathbb{T}^d$, which has total mass $1$, so its $L^p$ norms are those here. The paper does not fix a norm on the product; here it is the maximum of the two norms, and the norm of $W^{1,\bar\gamma}$ is the maximum norm of [[Torus-Sobolev-Space]]. Both are equivalent to the usual choices.
- The paper's integrands are written with functions on $\mathbb{T}^d$; here they are representatives on $\mathbb{R}^d$, integrated over $Q$. The definitions are in `MFG.Spec.Weak.PowerGrowthSpace`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `MFG.Weak.PowerGrowth.X`, in `MFG.Spec.Weak.PowerGrowthSpace`

```lean
MFG.Weak.PowerGrowth.X {d : ℕ}
  {H : MFG.Systems.PowerGrowth.Point d → MFG.Systems.PowerGrowth.Point d → ℝ → ℝ}
  {DpH :
    MFG.Systems.PowerGrowth.Point d →
      MFG.Systems.PowerGrowth.Point d → ℝ → MFG.Systems.PowerGrowth.Point d}
  (hpow : MFG.Systems.PowerGrowth.HypothesisPowerGrowth H DpH) : Type
```

## Lean dependencies

- [[Power-Growth-Coordinate-Setting]]
- [[Power-Growth-Hypothesis]]
<!-- generated:end -->

---
type: "theorem"
title: "Properties of the Bregman divergence"
summary: "The Bregman divergence of a convex differentiable function is nonnegative, vanishes only on the diagonal if the function is strictly convex, and satisfies the three-point identity."
tags: ["convex-analysis", "bregman", "project-lemma"]
aliases: ["three-point identity"]
lean: ["AnalysisBase.Convex.bregman_nonneg", "AnalysisBase.Convex.bregman_eq_zero_iff", "AnalysisBase.Convex.bregman_three_point", "AnalysisBase.Convex.bregman_self"]
challenge: "Challenges.AnalysisBase.Convex.Bregman"
task: "CONVEX-BREGMAN-DIVERGENCE"
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, $\Phi : X \to \mathbb{R}$ Fréchet differentiable at every point with derivative $D\Phi(x) \in X^*$, and $D_\Phi$ its [[Bregman-Divergence]].

1. $D_\Phi(a,a) = 0$.
2. For all $a,b,c$: $D_\Phi(a,c) - D_\Phi(a,b) - D_\Phi(b,c) = \langle D\Phi(b) - D\Phi(c),\, a - b\rangle$ (three-point identity). This holds for any $\Phi$ and any map $D\Phi$, with no convexity or differentiability.
3. If $\Phi$ is convex, $D_\Phi(a,b) \ge 0$.
4. If $\Phi$ is strictly convex, $D_\Phi(a,b) = 0$ if and only if $a = b$.

## Why it matters

The Bregman divergence is the distance used by mirror descent and by monotone-operator arguments; the three-point identity is the basic step in the convergence proofs of mirror iterations.

## Proof idea

Items 1 and 2 are linearity of $D\Phi(b)$ and ring arithmetic. For 3, restrict $\Phi$ to the line $t \mapsto b + t(a-b)$: it is convex with derivative $\langle D\Phi(b), a-b\rangle$ at $t = 0$, and a convex function lies above its tangent, in the form of Mathlib's `ConvexOn.le_slope_of_hasDerivAt` (slope from $0$ to $1$ is at least the derivative at $0$). For 4, if $D_\Phi(a,b) = 0$ and $a \ne b$, strict convexity at the midpoint $m$ of $a,b$ gives $\Phi(m) < \frac12\Phi(a) + \frac12\Phi(b)$, while $D_\Phi(m,b) \ge 0$ together with $D_\Phi(a,b) = 0$ and linearity of $D\Phi(b)$ gives the opposite inequality.

## Fidelity

Item 3 needs only convexity on the whole space, item 4 strict convexity on the whole space, and both need `HasFDerivAt` at every point, which is stronger than needed only in that it is global. Mathlib has the tangent inequality for convex functions along a line but no statement of $D_\Phi \ge 0$ in this form, and no definition of the Bregman divergence; TauCeti has `ConvexOn.add_le_of_isLocalMinOn_sub`, a related but different tangent statement. The statements are not vacuous: $\Phi(x) = \|x\|^2$ on a Hilbert space gives $D_\Phi(a,b) = \|a-b\|^2$. The Lean proofs were adapted from a private formalization; item 3 there assumed a bundled "mirror potential" structure, here replaced by its two relevant hypotheses.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Bregman`

**Lean:** `AnalysisBase.Convex.bregman_nonneg`, in `AnalysisBase.Convex.Bregman`

```lean
AnalysisBase.Convex.bregman_nonneg.{u_1} {X : Type u_1} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Φ : X → ℝ} {DΦ : X → StrongDual ℝ X} (hconv : ConvexOn ℝ Set.univ Φ)
  (hd : ∀ (x : X), HasFDerivAt Φ (DΦ x) x) (a b : X) : 0 ≤ AnalysisBase.Convex.bregman Φ DΦ a b
```

**Proof record:** [[Bregman-Divergence-Properties.proof]]

## Lean dependencies

- [[Bregman-Divergence]]
<!-- generated:end -->

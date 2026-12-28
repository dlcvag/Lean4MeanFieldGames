---
type: "definition"
title: "Bregman divergence"
summary: "For a differentiable potential Φ on a real normed space, D_Φ(a,b) = Φ(a) − Φ(b) − DΦ(b)(a − b)."
tags: ["convex-analysis", "bregman", "project-lemma"]
aliases: ["Bregman distance"]
lean: ["AnalysisBase.Convex.bregman"]
sources: []
authored_by: ["claude"]
---

## Statement

Let $X$ be a real normed space, $\Phi : X \to \mathbb{R}$, and let $D\Phi : X \to X^*$ be a map into the continuous dual. The *Bregman divergence* of $\Phi$ is
$$D_\Phi(a,b) = \Phi(a) - \Phi(b) - \langle D\Phi(b),\, a - b\rangle .$$

## Fidelity

The derivative $D\Phi$ is a separate argument, not `fderiv`: `fderiv` is $0$ where $\Phi$ is not differentiable, so a definition through it would silently change meaning off the differentiable points. The theorems about $D_\Phi$ assume `HasFDerivAt Φ (DΦ x) x` at every point, which ties $D\Phi$ to $\Phi$. No printed source is cited: the definition is the textbook one (Bregman 1967).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Convex.bregman`, in `AnalysisBase.Spec.Convex.Bregman`

```lean
AnalysisBase.Convex.bregman.{u_1} {X : Type u_1} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (Φ : X → ℝ) (DΦ : X → StrongDual ℝ X) (a b : X) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

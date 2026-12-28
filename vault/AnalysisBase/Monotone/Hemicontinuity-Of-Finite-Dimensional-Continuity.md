---
type: "theorem"
title: "Hemicontinuity from continuity on finite-dimensional subspaces"
summary: "If u ↦ ⟨A u, φ⟩ is continuous on K ∩ M for every finite-dimensional M, then A is hemicontinuous on the convex set K."
tags: ["analysis", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn_finiteDim"]
challenge: "Challenges.AnalysisBase.Monotone.StrictUniqueness"
sources: []
authored_by: ["antigravity", "claude"]
---

## Statement

Let $X$ be a real normed space, $K \subseteq X$ convex and $A : X \to X'$. Suppose that for every finite-dimensional subspace $M \subseteq X$ and every $\varphi \in X$ the map $u \mapsto \langle Au, \varphi\rangle$ is continuous on $K \cap M$. Then $A$ is [[Hemicontinuous-Operator|hemicontinuous]] on $K$.

## Why it matters

Continuity on finite-dimensional subspaces is the hypothesis of the Galerkin approach to Browder–Minty, while the library's existence theorems ask for hemicontinuity; this bridges the two. It weakens the hypothesis of [[Norm-Continuity-Implies-Hemicontinuity]].

## Proof idea

For $u, v \in K$ the segment $\theta \mapsto (1-\theta)u + \theta v$, $\theta \in [0,1]$, is continuous and lies in $K$ (convexity) and in the span of $\{u, v\}$, which is finite-dimensional; compose.

## Fidelity

Continuity is of each scalar pairing, that is, weak-* continuity into $X'$. No printed source states this result: it is a project lemma (section 7 of `plan.md`), and the panel's agreement is the evidence that it is the statement wanted. Its Lean proof was adapted from an unpublished formalization, which is not cited as a source for the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.StrictUniqueness`

**Lean:** `AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn_finiteDim`, in `AnalysisBase.Monotone.StrictUniqueness`

```lean
AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn_finiteDim.{u_1} {X : Type u_1}
  [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X} (hK_conv : Convex ℝ K)
  {A : X → StrongDual ℝ X}
  (hFin :
    ∀ (M : Submodule ℝ X),
      FiniteDimensional ℝ ↥M → ∀ (φ : X), ContinuousOn (fun u => (A u) φ) (K ∩ ↑M)) :
  AnalysisBase.Monotone.IsHemicontinuousOperator K A
```

**Proof record:** [[Hemicontinuity-Of-Finite-Dimensional-Continuity.proof]]

## Lean dependencies

- [[Hemicontinuous-Operator]]
<!-- generated:end -->

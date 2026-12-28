---
type: "theorem"
title: "Equivalence of Comparable Complete Norms"
summary: "If a real vector space is complete under two norms and one is bounded by a constant multiple of the other, then the two norms are equivalent."
tags: ["analysis", "functional-analysis", "banach-spaces", "open-mapping"]
aliases: ["Brezis Corollary 2.8"]
lean: ["AnalysisBase.FunctionalAnalysis.comparable_complete_norms_equivalent"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real vector space equipped with two norms $\|\cdot\|_1$ and $\|\cdot\|_2$ sharing the same additive group structure and real scalar multiplication, such that $(E, \|\cdot\|_1)$ and $(E, \|\cdot\|_2)$ are both complete. If there exists $C \in \mathbb{R}$ such that $\|x\|_2 \le C \|x\|_1$ for all $x \in E$, then there exists $c > 0$ such that

$$\|x\|_1 \le c \|x\|_2 \quad \text{for all } x \in E.$$

## Why it matters

This corollary of the bounded inverse theorem is the standard way to prove that two norms on a Sobolev or PDE function space are equivalent once completeness of both is known.

## Proof idea

The identity map $(E, \|\cdot\|_1) \to (E, \|\cdot\|_2)$ is a continuous linear bijection between Banach spaces. By the open mapping / bounded inverse theorem, its inverse is continuous, yielding $\|x\|_1 \le c \|x\|_2$ with $c = \|\mathrm{id}^{-1}\| + 1 > 0$.

## Fidelity

This is Brezis (2011), Corollary 2.8, printed p. 35. In Lean, the two norms are passed as `(n₁ n₂ : NormedAddCommGroup E)` with explicit compatibility hypotheses `hadd : n₁.toAddCommGroup = n₂.toAddCommGroup` and `hsmul : hns₁.toSMul = hns₂.toSMul`, plus completeness instances for both uniformities. Vacuity check: satisfied by any two equivalent norms on a Banach space (e.g., $\ell^1$ and $\ell^\infty$ on $\mathbb{R}^2$), with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

**Lean:** `AnalysisBase.FunctionalAnalysis.comparable_complete_norms_equivalent`, in `AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

```lean
AnalysisBase.FunctionalAnalysis.comparable_complete_norms_equivalent.{u_1} {E : Type u_1}
  (n₁ n₂ : NormedAddCommGroup E) (hadd : n₁.toAddCommGroup = n₂.toAddCommGroup)
  (hns₁ : NormedSpace ℝ E) (hns₂ : NormedSpace ℝ E) (hsmul : hns₁.toSMul = hns₂.toSMul)
  (hc₁ : CompleteSpace E) (hc₂ : CompleteSpace E) {C : ℝ} (hC : ∀ (x : E), ‖x‖ ≤ C * ‖x‖) :
  ∃ c > 0, ∀ (x : E), ‖x‖ ≤ c * ‖x‖
```

**Proof record:** [[Comparable-Complete-Norms-Equivalent.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Characterization of Weak-* Closed Hyperplanes in the Dual"
summary: "An affine hyperplane {f in E' | phi(f) = alpha} defined by a nonzero linear functional phi on E' is weak-* closed if and only if phi is evaluation at a nonzero element of E."
tags: ["analysis", "functional-analysis", "weak-star", "duality"]
aliases: ["Brezis Corollary 3.15"]
lean: ["AnalysisBase.FunctionalAnalysis.weakStar_hyperplane_isClosed_iff"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.WeakTopologyBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real seminormed space, let $\varphi : E' \to \mathbb{R}$ be a nonzero linear functional on the continuous dual $E'$, and let $\alpha \in \mathbb{R}$. Then the affine hyperplane

$$\{f \in E' \mid \varphi(f) = \alpha\}$$

is closed in the weak-* topology $\sigma(E', E)$ if and only if there exists a nonzero element $x_0 \in E$ such that $\varphi(f) = f(x_0)$ for all $f \in E'$.

## Why it matters

This identifies the weak-* closed hyperplanes in $E'$ directly with evaluations by elements of $E$, reflecting the fundamental fact that the continuous dual of $(E', \sigma(E', E))$ is $E$.

## Proof idea

Pick $f_1 \in E'$ with $\varphi(f_1) = \alpha$. Translation by $f_1$ is a weak-* homeomorphism, so $\{\varphi = \alpha\}$ is weak-* closed if and only if $\ker \varphi$ is weak-* closed, which holds if and only if $\varphi$ is weak-* continuous (`LinearMap.continuous_iff_isClosed_ker`). Since every weak-* continuous functional on $E'$ is evaluation at some $x_0 \in E$ (`LinearMap.dualEmbedding_surjective`), and $\varphi \ne 0$ forces $x_0 \ne 0$, the equivalence follows.

## Fidelity

This is Brezis (2011), Corollary 3.15, printed p. 65, generalized to any real seminormed space `[SeminormedAddCommGroup E] [NormedSpace ℝ E]`. Vacuity check: holds for any nonzero linear functional $\varphi$ on `StrongDual ℝ E` and any $\alpha \in \mathbb{R}$, with no partial operations.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.weakStar_hyperplane_isClosed_iff`, in `AnalysisBase.FunctionalAnalysis.WeakTopologyBasics`

```lean
AnalysisBase.FunctionalAnalysis.weakStar_hyperplane_isClosed_iff.{u_1} {E : Type u_1}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] (φ : StrongDual ℝ E →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (α : ℝ) :
  IsClosed {f | φ (WeakDual.toStrongDual f) = α} ↔ ∃ x₀, x₀ ≠ 0 ∧ ∀ (f : StrongDual ℝ E), φ f = f x₀
```

**Proof record:** [[WeakStar-Hyperplane-Closed-Iff.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

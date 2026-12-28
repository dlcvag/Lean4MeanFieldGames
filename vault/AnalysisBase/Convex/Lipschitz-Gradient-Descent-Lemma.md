---
type: "theorem"
title: "Descent lemma for a Lipschitz derivative"
summary: "If the derivative of f is L-Lipschitz, f differs from its tangent plane by at most L/2 times the squared distance."
tags: ["analysis", "convexity", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.abs_sub_tangent_le_of_lipschitz", "AnalysisBase.Convex.abs_sub_inner_le_of_lipschitz_gradient"]
challenge: "Challenges.AnalysisBase.Convex.GradientQuadraticBounds"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $G$ be a real normed space and $f:G\to\mathbb R$ with Fréchet derivative $D(z)$ at every $z$ such that $\|D(z_1)-D(z_2)\|\le L\|z_1-z_2\|$. Then
$$|f(y)-f(x)-\langle D(x),y-x\rangle|\le \tfrac L2\|y-x\|^2\quad\text{for all }x,y.$$
On a real Hilbert space with $\nabla f$ $L$-Lipschitz, $|f(y)-f(x)-\langle\nabla f(x),y-x\rangle|\le\tfrac L2\|y-x\|^2$.

## Why it matters

It is the descent lemma of smooth optimization, used to bound the Lagrangian along gradient steps.

## Proof idea

Along $w=y-x$ the error $e(t)=f(x+tw)-f(x)-t\langle D(x),w\rangle$ has $|e'(t)|=|\langle D(x+tw)-D(x),w\rangle|\le Lt\|w\|^2$. So $\tfrac L2t^2\|w\|^2\pm e(t)$ are monotone on $[0,1]$, and evaluating at $0$ and $1$ gives both bounds.

## Fidelity

No inner product or completeness is needed for the general form, only the operator norm of the derivative; $L$ is not assumed nonnegative, since the Lipschitz hypothesis forces it when the space is nontrivial. A project lemma, generalized from a paper formalization. There was no descent lemma in Mathlib or the library when this was written.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GradientQuadraticBounds`

**Lean:** `AnalysisBase.Convex.abs_sub_tangent_le_of_lipschitz`, in `AnalysisBase.Convex.GradientQuadraticBounds`

```lean
AnalysisBase.Convex.abs_sub_tangent_le_of_lipschitz.{u_1} {G : Type u_1} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : G → ℝ} {D : G → StrongDual ℝ G} {L : ℝ}
  (hD : ∀ (z : G), HasFDerivAt f (D z) z) (hlip : ∀ (z₁ z₂ : G), ‖D z₁ - D z₂‖ ≤ L * ‖z₁ - z₂‖)
  (x y : G) : |f y - f x - (D x) (y - x)| ≤ L / 2 * ‖y - x‖ ^ 2
```

**Proof record:** [[Lipschitz-Gradient-Descent-Lemma.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

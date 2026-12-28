---
type: "theorem"
title: "Strict convexity from strict monotonicity of the inner-product gradient"
summary: "On a convex subset of a real inner product space, a function whose Riesz gradient is strictly monotone is strictly convex."
tags: ["analysis", "convexity", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_inner"]
challenge: "Challenges.AnalysisBase.Convex.StrictMonotoneGradient"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real inner product space, let $s \subseteq E$ be convex, let $f : E \to \mathbb{R}$, and let $g : E \to E$ represent the Fréchet derivative of $f$ at every $x \in s$ via the inner product (that is, $Df(x)(v) = \langle g(x), v \rangle$ for all $v \in E$). If
$$
\langle g(x) - g(y), x - y \rangle > 0
$$
for all $x, y \in s$ with $x \neq y$, then $f$ is strictly convex on $s$.

## Why it matters

Converse criterion for strict convexity in terms of the Riesz gradient on inner product spaces.

## Proof idea

Applies `strictConvexOn_of_fderiv_strictMono` with $df(x) = \langle g(x), \cdot \rangle$.

## Fidelity

No source prints this statement; it is a project lemma, the specialization of [[StrictConvexOn-Of-Fderiv-StrictMono]] to a real inner product space, with the derivative written as $v \mapsto \langle g(x), v \rangle$. Ekeland and Témam (1999), Chapter I, §5.2, print two neighbouring results for a Gâteaux-differentiable function $F$ on a convex subset $\mathcal{A}$ of a real locally convex space $V$ (Definition I.5.2, printed p. 23): Proposition I.5.4 (printed pp. 24–25), whose strict part says that $F$ is strictly convex over $\mathcal{A}$ exactly when $F(v) > F(u) + \langle F'(u), v - u \rangle$ for all $u \neq v$ in $\mathcal{A}$ ((5.14) $\Leftrightarrow$ (5.15)), and Proposition I.5.5 (printed pp. 25–26), which says that $F$ is convex exactly when $F'$ is monotone (5.20). Neither says that strict monotonicity of the derivative gives strict convexity. The statement follows by the argument printed for the converse half of Proposition I.5.5, with strict inequalities: along a segment, $\phi(\lambda) = F(u + \lambda(v - u))$ has the strictly increasing derivative $\phi'(\lambda) = \langle F'(u + \lambda(v - u)), v - u \rangle$, so $\phi$ is strictly convex on $[0, 1]$.

The source assumes only a Gâteaux differential. This note assumes more: a Fréchet derivative at every point of $s$, on a real inner product space. A Fréchet derivative is a Gâteaux derivative, so the hypothesis is stronger than the source's setting, and the note makes no claim for a function that is only Gâteaux differentiable. The space need not be complete: the representing vector $g(x)$ is a hypothesis, so the Riesz representation theorem is not used.

Vacuity check: uses explicit `HasFDerivAt f (innerSL ℝ (g x)) x` witnesses for all $x \in s$; satisfied by $f(x) = \frac{1}{2}\Vert x \Vert^2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.StrictMonotoneGradient`

**Lean:** `AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_inner`, in `AnalysisBase.Convex.StrictMonotoneGradient`

```lean
AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_inner.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set E} (hs : Convex ℝ s) {f : E → ℝ}
  {g : E → E} (hf : ∀ x ∈ s, HasFDerivAt f ((innerSL ℝ) (g x)) x)
  (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < inner ℝ (g x - g y) (x - y)) : StrictConvexOn ℝ s f
```

**Proof record:** [[StrictConvexOn-Of-Gradient-StrictMono-Inner.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

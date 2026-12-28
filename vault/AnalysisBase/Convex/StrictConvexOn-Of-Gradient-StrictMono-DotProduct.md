---
type: "theorem"
title: "Strict convexity from strict monotonicity of the coordinate gradient"
summary: "On a convex subset of $\\mathbb{R}^d$, a function whose coordinate gradient is strictly monotone with respect to the dot product is strictly convex."
tags: ["analysis", "convexity", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_dotProduct"]
challenge: "Challenges.AnalysisBase.Convex.StrictMonotoneGradient"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $d \in \mathbb{N}$, let $s \subseteq \mathbb{R}^d$ be convex, let $f : \mathbb{R}^d \to \mathbb{R}$, and let $g : \mathbb{R}^d \to \mathbb{R}^d$ represent the Fréchet derivative of $f$ at every $x \in s$ in coordinates (that is, $Df(x)(v) = \sum_{i=1}^d g(x)_i v_i$ for all $v \in \mathbb{R}^d$). If
$$
\bigl(g(x) - g(y)\bigr) \cdot (x - y) > 0
$$
for all $x, y \in s$ with $x \neq y$, then $f$ is strictly convex on $s$.

## Why it matters

Provides the coordinate-space converse criterion for strict convexity on `Fin d → ℝ`.

## Proof idea

Applies `strictConvexOn_of_fderiv_strictMono` to the coordinate linear functionals $x \mapsto \sum_i g(x)_i \mathrm{proj}_i$ and rewrites their difference on $x - y$ as `dotProduct (g x - g y) (x - y)`.

## Fidelity

No source prints this statement; it is a project lemma, the specialization of [[StrictConvexOn-Of-Fderiv-StrictMono]] to the coordinate space `Fin d → ℝ`, with the derivative written through its coordinate gradient. Ekeland and Témam (1999), Chapter I, §5.2, print two neighbouring results for a Gâteaux-differentiable function $F$ on a convex subset $\mathcal{A}$ of a real locally convex space $V$ (Definition I.5.2, printed p. 23): Proposition I.5.4 (printed pp. 24–25), whose strict part says that $F$ is strictly convex over $\mathcal{A}$ exactly when $F(v) > F(u) + \langle F'(u), v - u \rangle$ for all $u \neq v$ in $\mathcal{A}$ ((5.14) $\Leftrightarrow$ (5.15)), and Proposition I.5.5 (printed pp. 25–26), which says that $F$ is convex exactly when $F'$ is monotone (5.20). Neither says that strict monotonicity of the derivative gives strict convexity. The statement follows by the argument printed for the converse half of Proposition I.5.5, with strict inequalities: along a segment, $\phi(\lambda) = F(u + \lambda(v - u))$ has the strictly increasing derivative $\phi'(\lambda) = \langle F'(u + \lambda(v - u)), v - u \rangle$, so $\phi$ is strictly convex on $[0, 1]$.

The source assumes only a Gâteaux differential. This note assumes more: a Fréchet derivative at every point of $s$, on $\mathbb{R}^d$. A Fréchet derivative is a Gâteaux derivative, so the hypothesis is stronger than the source's setting, and the note makes no claim for a function that is only Gâteaux differentiable.

Vacuity check: uses explicit `HasFDerivAt` witnesses at every $x \in s$; satisfied by $f(x) = \frac{1}{2}\sum_i x_i^2$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.StrictMonotoneGradient`

**Lean:** `AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_dotProduct`, in `AnalysisBase.Convex.StrictMonotoneGradient`

```lean
AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_dotProduct {d : ℕ} {s : Set (Fin d → ℝ)}
  (hs : Convex ℝ s) {f : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
  (hf : ∀ x ∈ s, HasFDerivAt f (∑ i, g x i • ContinuousLinearMap.proj i) x)
  (hmono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < (g x - g y) ⬝ᵥ (x - y)) : StrictConvexOn ℝ s f
```

**Proof record:** [[StrictConvexOn-Of-Gradient-StrictMono-DotProduct.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

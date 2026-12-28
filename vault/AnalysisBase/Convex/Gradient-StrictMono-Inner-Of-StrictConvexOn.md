---
type: "theorem"
title: "Inner-product gradient of a strictly convex function is strictly monotone"
summary: "On a real inner product space, the Riesz gradient of a strictly convex function satisfies $\\langle g_p - g_q, p - q \\rangle > 0$ for distinct points $p, q$."
tags: ["analysis", "convexity", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.gradient_strictMono_inner_of_strictConvexOn"]
challenge: "Challenges.AnalysisBase.Convex.StrictMonotoneGradient"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real inner product space, let $s \subseteq E$, and let $f : E \to \mathbb{R}$ be strictly convex on $s$. If $p, q \in s$ with $p \neq q$, and $g_p, g_q \in E$ represent the Fréchet derivatives of $f$ at $p$ and $q$ via the inner product (that is, $Df(p)(v) = \langle g_p, v \rangle$ and $Df(q)(v) = \langle g_q, v \rangle$ for all $v \in E$), then
$$
\langle g_p - g_q, p - q \rangle > 0.
$$

## Why it matters

Gives the inner-product form of strict gradient monotonicity on Hilbert and Euclidean spaces, directly usable in variational inequalities and MFG monotonicity estimates.

## Proof idea

Applies `fderiv_strictMono_of_strictConvexOn` to `innerSL ℝ gp` and `innerSL ℝ gq` and simplifies `(innerSL ℝ gp - innerSL ℝ gq) (p - q) = inner ℝ (gp - gq) (p - q)`.

## Fidelity

Inner-product specialization of `fderiv_strictMono_of_strictConvexOn`. No source prints this statement; it is a project lemma. It follows from the strict tangent bound (5.15) of Ekeland and Témam (1999), Chapter I, §5.2, Proposition I.5.4, printed p. 25, applied to $(p,q)$ and to $(q,p)$, with the two strict inequalities added. The source uses a Gâteaux differential on a real locally convex space; this note assumes Fréchet derivatives, which are Gâteaux derivatives, so its hypothesis is stronger than the source's.

Vacuity check: uses explicit `HasFDerivAt f (innerSL ℝ gp) p` and `HasFDerivAt f (innerSL ℝ gq) q` witnesses; satisfied by $f(x) = \frac{1}{2}\Vert x \Vert^2$ with $g_x = x$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.StrictMonotoneGradient`

**Lean:** `AnalysisBase.Convex.gradient_strictMono_inner_of_strictConvexOn`, in `AnalysisBase.Convex.StrictMonotoneGradient`

```lean
AnalysisBase.Convex.gradient_strictMono_inner_of_strictConvexOn.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f)
  {p q : E} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) {gp gq : E}
  (hgp : HasFDerivAt f ((innerSL ℝ) gp) p) (hgq : HasFDerivAt f ((innerSL ℝ) gq) q) :
  0 < inner ℝ (gp - gq) (p - q)
```

**Proof record:** [[Gradient-StrictMono-Inner-Of-StrictConvexOn.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

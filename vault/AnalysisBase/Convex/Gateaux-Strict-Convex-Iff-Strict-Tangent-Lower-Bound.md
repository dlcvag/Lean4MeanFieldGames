---
type: "theorem"
title: "Strict convexity via strict Gâteaux tangent lower bound"
summary: "A Gâteaux-differentiable function on a convex subset of a real normed space is strictly convex if and only if it lies strictly above its tangent hyperplanes away from the basepoint."
tags: ["analysis", "convex-analysis", "gateaux-derivative"]
aliases: []
lean: ["AnalysisBase.Convex.strictConvexOn_iff_tangent_lt"]
challenge: "Challenges.AnalysisBase.Convex.GateauxConvexity"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space, let $C \subseteq E$ be a convex subset, and let $F : E \to \mathbb{R}$ be Gâteaux-differentiable at every point of $C$ with Gâteaux derivative $F' : E \to E^*$ (meaning that for every $x \in C$ and $v \in E$, the function $t \mapsto F(x + t v)$ has derivative $F'(x)(v)$ at $t = 0$).
Then $F$ is strictly convex on $C$ if and only if
$$
F(u) + F'(u)(v - u) < F(v) \qquad \text{for all } u, v \in C \text{ with } u \ne v.
$$

## Why it matters

Strict tangent lower bounds certify uniqueness of minimizers for Gâteaux-differentiable functionals and yield strict monotonicity of the derivative in [[Gateaux-Strict-Convex-Iff-Strictly-Monotone-Derivative]].

## Proof idea

If $F$ is strictly convex on $C$, it is convex, so by [[Gateaux-Convex-Iff-Tangent-Lower-Bound]] the tangent bound holds at the midpoint $m = \frac{1}{2} u + \frac{1}{2} v$ for $u \ne v$, while strict convexity gives $F(m) < \frac{1}{2} F(u) + \frac{1}{2} F(v)$, combining to $F(u) + F'(u)(v - u) < F(v)$. Conversely, for $u \ne v$ and $a, b > 0$ with $a + b = 1$, $z = a u + b v$ differs from both $u$ and $v$, so the convex combination of the strict tangent bounds at $z$ gives $F(z) < a F(u) + b F(v)$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter I, §5.2, Proposition I.5.4, printed p. 25 (equivalence (5.14) $\Leftrightarrow$ (5.15)).

As in [[Gateaux-Convex-Iff-Tangent-Lower-Bound]], $F$ and $F'$ are total maps constrained on $C$ via two-sided `HasDerivAt` along all directions $v \in E$.

Vacuity check: Gâteaux differentiability is certified explicitly by `HasDerivAt`, and no partial functions or default values occur. No project-specific definition enters the statement.

**Scope: the normed case of the source.** Ekeland and Témam state Proposition I.5.4 for a function on a real locally convex space $V$ in duality with $V^*$, with the Gâteaux differential $F'(u)$ in $V^*$ (printed p. 23, Definition I.5.2). This note proves only the case in which $E$ is a real normed space and $F'(x)$ lies in its continuous dual $E^*$. It does not cover the locally convex spaces that are not normable, for example $\mathbb{R}^{\mathbb{N}}$ with the product topology, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GateauxConvexity`

**Lean:** `AnalysisBase.Convex.strictConvexOn_iff_tangent_lt`, in `AnalysisBase.Convex.GateauxConvexity`

```lean
AnalysisBase.Convex.strictConvexOn_iff_tangent_lt.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
  (hderiv : ∀ x ∈ C, ∀ (v : E), HasDerivAt (fun t => F (x + t • v)) ((F' x) v) 0) :
  StrictConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → F u + (F' u) (v - u) < F v
```

**Proof record:** [[Gateaux-Strict-Convex-Iff-Strict-Tangent-Lower-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Convexity via Gâteaux tangent lower bound"
summary: "A Gâteaux-differentiable function on a convex subset of a real normed space is convex if and only if it lies everywhere above its tangent hyperplanes."
tags: ["analysis", "convex-analysis", "gateaux-derivative"]
aliases: []
lean: ["AnalysisBase.Convex.convexOn_iff_tangent_le"]
challenge: "Challenges.AnalysisBase.Convex.GateauxConvexity"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space, let $C \subseteq E$ be a convex subset, and let $F : E \to \mathbb{R}$ be Gâteaux-differentiable at every point of $C$ with Gâteaux derivative $F' : E \to E^*$ (meaning that for every $x \in C$ and $v \in E$, the function $t \mapsto F(x + t v)$ has derivative $F'(x)(v)$ at $t = 0$).
Then $F$ is convex on $C$ if and only if
$$
F(u) + F'(u)(v - u) \le F(v) \qquad \text{for all } u, v \in C.
$$

## Why it matters

This first-order characterization of convexity connects Gâteaux differentiability to subdifferential inequalities and is the immediate bridge to monotonicity of the derivative in [[Gateaux-Convex-Iff-Monotone-Derivative]].

## Proof idea

If $F$ is convex on $C$, restricting to the segment $t \mapsto F(u + t(v - u))$ on $[0, 1]$ shows that its derivative at $0$ is at most the secant slope $F(v) - F(u)$. Conversely, given $u, v \in C$ and $a, b \ge 0$ with $a + b = 1$, set $z := a u + b v \in C$; taking the convex combination of the tangent lower bounds at $z$ evaluated at $u$ and $v$ cancels the linear term $F'(z)(a(u - z) + b(v - z)) = 0$ and yields $F(z) \le a F(u) + b F(v)$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter I, §5.2, Proposition I.5.4, printed pp. 24–25 (equivalence (5.12) $\Leftrightarrow$ (5.13)).

Lean states $F : E \to \mathbb{R}$ and $F' : E \to E^*$ as total functions constrained only on $C$, with two-sided directional derivatives `HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0` for all $x \in C$ and $v \in E$ (equivalent to the right-hand limit in Definition I.5.2 by linearity of $F'(x)$).

Vacuity check: Gâteaux differentiability is certified explicitly by `HasDerivAt` rather than bare `fderiv`, and no partial functions, divisions, or integrals appear. No project-specific definition enters the statement.

**Scope: the normed case of the source.** Ekeland and Témam state Proposition I.5.4 for a function on a real locally convex space $V$ in duality with $V^*$, with the Gâteaux differential $F'(u)$ in $V^*$ (printed p. 23, Definition I.5.2). This note proves only the case in which $E$ is a real normed space and $F'(x)$ lies in its continuous dual $E^*$. It does not cover the locally convex spaces that are not normable, for example $\mathbb{R}^{\mathbb{N}}$ with the product topology, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GateauxConvexity`

**Lean:** `AnalysisBase.Convex.convexOn_iff_tangent_le`, in `AnalysisBase.Convex.GateauxConvexity`

```lean
AnalysisBase.Convex.convexOn_iff_tangent_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
  (hderiv : ∀ x ∈ C, ∀ (v : E), HasDerivAt (fun t => F (x + t • v)) ((F' x) v) 0) :
  ConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, F u + (F' u) (v - u) ≤ F v
```

**Proof record:** [[Gateaux-Convex-Iff-Tangent-Lower-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

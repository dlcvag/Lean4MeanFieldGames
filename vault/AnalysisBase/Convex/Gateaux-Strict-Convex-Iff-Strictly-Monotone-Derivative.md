---
type: "theorem"
title: "Strict convexity via strict monotonicity of the Gâteaux derivative"
summary: "A Gâteaux-differentiable function on a convex subset of a real normed space is strictly convex if and only if its Gâteaux derivative is strictly monotone."
tags: ["analysis", "convex-analysis", "gateaux-derivative", "monotone-operators", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.strictConvexOn_iff_strictMono_gateaux"]
challenge: "Challenges.AnalysisBase.Convex.GateauxConvexity"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space, let $C \subseteq E$ be a convex subset, and let $F : E \to \mathbb{R}$ be Gâteaux-differentiable at every point of $C$ with Gâteaux derivative $F' : E \to E^*$ (meaning that for every $x \in C$ and $v \in E$, the function $t \mapsto F(x + t v)$ has derivative $F'(x)(v)$ at $t = 0$).
Then $F$ is strictly convex on $C$ if and only if
$$
0 < (F'(u) - F'(v))(u - v) \qquad \text{for all } u, v \in C \text{ with } u \ne v.
$$

## Why it matters

Strict monotonicity of the Gâteaux derivative is the standard criterion for strict convexity of differentiable energy functionals and uniqueness of solutions to monotone Euler–Lagrange equations.

## Proof idea

If $F$ is strictly convex on $C$, adding the two strict tangent inequalities of [[Gateaux-Strict-Convex-Iff-Strict-Tangent-Lower-Bound]] at $(u, v)$ and $(v, u)$ gives $(F'(u) - F'(v))(u - v) > 0$. Conversely, for $u, v \in C$ with $u \ne v$, the scalar function $\varphi(t) := F(u + t(v - u))$ on $[0, 1]$ has strictly increasing derivative $\varphi'(t) = F'(u + t(v - u))(v - u)$ on $(0, 1)$, so $\varphi$ is strictly convex on $[0, 1]$.

## Fidelity

Addition complementing Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter I, §5.2, Proposition I.5.5, printed pp. 25–26.

Proposition I.5.5 in the book states only the non-strict equivalence ([[Gateaux-Convex-Iff-Monotone-Derivative]]) and omits both directions of the strict counterpart; both directions hold under the exact same hypotheses and are proved here.

Vacuity check: Gâteaux differentiability is certified explicitly via `HasDerivAt`, and no partial functions or default values appear. No project-specific definition enters the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GateauxConvexity`

**Lean:** `AnalysisBase.Convex.strictConvexOn_iff_strictMono_gateaux`, in `AnalysisBase.Convex.GateauxConvexity`

```lean
AnalysisBase.Convex.strictConvexOn_iff_strictMono_gateaux.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {F : E → ℝ}
  {F' : E → StrongDual ℝ E}
  (hderiv : ∀ x ∈ C, ∀ (v : E), HasDerivAt (fun t => F (x + t • v)) ((F' x) v) 0) :
  StrictConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 0 < (F' u - F' v) (u - v)
```

**Proof record:** [[Gateaux-Strict-Convex-Iff-Strictly-Monotone-Derivative.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Convexity via monotonicity of the Gâteaux derivative"
summary: "A Gâteaux-differentiable function on a convex subset of a real normed space is convex if and only if its Gâteaux derivative is a monotone operator."
tags: ["analysis", "convex-analysis", "gateaux-derivative", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Convex.convexOn_iff_monotone_gateaux"]
challenge: "Challenges.AnalysisBase.Convex.GateauxConvexity"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ be a real normed space, let $C \subseteq E$ be a convex subset, and let $F : E \to \mathbb{R}$ be Gâteaux-differentiable at every point of $C$ with Gâteaux derivative $F' : E \to E^*$ (meaning that for every $x \in C$ and $v \in E$, the function $t \mapsto F(x + t v)$ has derivative $F'(x)(v)$ at $t = 0$).
Then $F$ is convex on $C$ if and only if
$$
0 \le (F'(u) - F'(v))(u - v) \qquad \text{for all } u, v \in C.
$$

## Why it matters

This equivalence links convex variational problems directly to monotone operator theory and variational inequalities, showing that Euler–Lagrange operators of convex functionals are monotone.

## Proof idea

If $F$ is convex on $C$, adding the two tangent inequalities of [[Gateaux-Convex-Iff-Tangent-Lower-Bound]] at $(u, v)$ and $(v, u)$ gives $(F'(u) - F'(v))(u - v) \ge 0$. Conversely, for $u, v \in C$, the scalar function $\varphi(t) := F(u + t(v - u))$ on $[0, 1]$ has derivative $\varphi'(t) = F'(u + t(v - u))(v - u)$, which is monotone on $(0, 1)$ by monotonicity of $F'$; hence $\varphi$ is convex on $[0, 1]$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter I, §5.2, Proposition I.5.5, printed pp. 25–26 (eq. (5.20)).

In the book, Proposition I.5.5 introduces $F$ on a convex subset $\mathscr{A} \subset V$, while eq. (5.20) prints $u_1, u_2 \in V$ where $\mathscr{A}$ is intended (row 12 of `paper_registry/misprints/EkelandTemam1999.md`). Lean consistently quantifies $u, v \in C$.

Vacuity check: Gâteaux differentiability is certified explicitly via `HasDerivAt`, and no partial functions or default values appear. No project-specific definition enters the statement.

**Scope: the normed case of the source.** Ekeland and Témam state Proposition I.5.5 for a function on a real locally convex space $V$ in duality with $V^*$, with the Gâteaux differential $F'(u)$ in $V^*$ (printed p. 23, Definition I.5.2). This note proves only the case in which $E$ is a real normed space and $F'(x)$ lies in its continuous dual $E^*$. It does not cover the locally convex spaces that are not normable, for example $\mathbb{R}^{\mathbb{N}}$ with the product topology, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GateauxConvexity`

**Lean:** `AnalysisBase.Convex.convexOn_iff_monotone_gateaux`, in `AnalysisBase.Convex.GateauxConvexity`

```lean
AnalysisBase.Convex.convexOn_iff_monotone_gateaux.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C) {F : E → ℝ} {F' : E → StrongDual ℝ E}
  (hderiv : ∀ x ∈ C, ∀ (v : E), HasDerivAt (fun t => F (x + t • v)) ((F' x) v) 0) :
  ConvexOn ℝ C F ↔ ∀ u ∈ C, ∀ v ∈ C, 0 ≤ (F' u - F' v) (u - v)
```

**Proof record:** [[Gateaux-Convex-Iff-Monotone-Derivative.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

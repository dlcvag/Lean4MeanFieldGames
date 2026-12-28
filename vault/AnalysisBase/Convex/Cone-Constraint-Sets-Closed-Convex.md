---
type: "theorem"
title: "Closedness and convexity of cone-constraint feasible sets"
summary: "A cone-convex, dual-cone scalarwise lower semicontinuous map produces closed convex perturbed feasible sets and a closed convex joint constraint set."
tags: ["analysis", "convex-analysis", "duality", "cone-constraints"]
aliases: []
lean: ["AnalysisBase.Convex.isClosed_convex_coneConstraint_sets"]
challenge: "Challenges.AnalysisBase.Convex.ConeConstraints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, let $A \subseteq V$ be closed and convex, and let $K \subseteq Y$ be a closed pointed convex cone with dual cone $K^* := \{ q \in Y^* : \forall y \in K,\, q(y) \ge 0 \}$.
Let $B : V \to Y$ satisfy:
- $K$-convexity on $A$: for all $u, v \in A$ and $a, b \ge 0$ with $a + b = 1$, $a B(u) + b B(v) - B(a u + b v) \in K$; and
- scalarwise lower semicontinuity on $A$ against $K^*$: for every $q \in K^*$, the function $u \mapsto q(B(u))$ is lower semicontinuous on $A$.

Then:
- for every $p \in Y$, the perturbed feasible set $C_p := \{ u \in A : p - B(u) \in K \}$ is closed and convex in $V$; and
- the joint constraint set $C := \{ (u, p) \in V \times Y : u \in A \text{ and } p - B(u) \in K \}$ is closed and convex in $V \times Y$.

## Why it matters

Closedness and convexity of the joint constraint set $C$ and slices $C_p$ establish that the cone-constraint perturbation function belongs to $\Gamma_0(V \times Y)$ ([[Cone-Perturbation-Proper-Closed-Convex]]) and guarantee primal existence in [[Cone-Strong-Duality-Coercive]].

## Proof idea

By Hahn–Banach hyperplane separation for the closed cone $K$, $p - B(u) \in K$ if and only if $q(B(u)) \le q(p)$ for all $q \in K^*$. Thus $C$ is the intersection over $q \in K^*$ of preimages of the closed epigraphs of $u \mapsto q(B(u))$ on $A$, hence closed. Convexity of $C$ follows directly from convexity of $A$, $K$-convexity of $B$, and cone closure of $K$. Each slice $C_p$ is the preimage of $C$ under the continuous affine map $u \mapsto (u, p)$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §5, Lemma III.5.1, printed pp. 64–65 (eqs. (5.9)–(5.12), (5.19)–(5.21)).

On p. 63 the book works with two pairs of locally convex topological vector spaces in duality, $V, V^*$ and $Y, Y^*$ (not reflexive Banach spaces); Lean specializes to real normed spaces, with $Y^*$ the continuous dual, and needs neither completeness nor reflexivity. The book also assumes $A$ nonempty and the feasible set (5.13) nonempty; the Lean statement needs neither, since closedness and convexity hold for empty sets. The cone preorder $B(u) \le p$ is written directly as `p - B u ∈ K` using Mathlib's `PointedCone`, and $K^*$ is `PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y)`.

Vacuity check: all hypotheses are standard and readily satisfiable (e.g., $A = V$, $K = [0, \infty)$ on $Y = \mathbb{R}$, $B$ continuous convex). No partial functions, integrals, or degenerate defaults appear in the statement. No project-specific definition enters the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConeConstraints`

**Lean:** `AnalysisBase.Convex.isClosed_convex_coneConstraint_sets`, in `AnalysisBase.Convex.ConeConstraints`

```lean
AnalysisBase.Convex.isClosed_convex_coneConstraint_sets.{u_1, u_2} {V : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Set V}
  (hA_closed : IsClosed A) (hA_conv : Convex ℝ A) (K : PointedCone ℝ Y) (hK_closed : IsClosed ↑K)
  (B : V → Y)
  (hB_conv :
    ∀ u ∈ A,
      ∀ v ∈ A, ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → a • B u + b • B v - B (a • u + b • v) ∈ K)
  (hB_lsc :
    ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip ↑K,
      LowerSemicontinuousOn (fun u => q (B u)) A) :
  (∀ (p : Y), IsClosed {u | u ∈ A ∧ p - B u ∈ K} ∧ Convex ℝ {u | u ∈ A ∧ p - B u ∈ K}) ∧
    IsClosed {w | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} ∧ Convex ℝ {w | w.1 ∈ A ∧ w.2 - B w.1 ∈ K}
```

**Proof record:** [[Cone-Constraint-Sets-Closed-Convex.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

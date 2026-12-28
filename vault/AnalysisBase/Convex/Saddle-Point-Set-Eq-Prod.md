---
type: "theorem"
title: "Product Structure of the Saddle-Point Set"
summary: "The set of saddle points of any function on a product A x B equals the Cartesian product of its primal and dual projections."
tags: ["analysis", "convex", "saddle-points"]
aliases: ["Proposition VI.1.4"]
lean: ["AnalysisBase.Convex.saddlePointSet_eq_prod"]
challenge: "Challenges.AnalysisBase.Convex.SaddlePoints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $E$ and $F$ be types, let $\beta$ be a preordered type, let $A \subseteq E$ and $B \subseteq F$ be subsets, and let $L : E \to F \to \beta$. Define the primal and dual saddle-point projections

$$A_0 = \{u \in A \mid \exists p \in B,\; \forall x \in A,\; \forall y \in B,\; L(u, y) \le L(x, p)\}$$

and

$$B_0 = \{p \in B \mid \exists u \in A,\; \forall x \in A,\; \forall y \in B,\; L(u, y) \le L(x, p)\}.$$

Then $A_0 \subseteq A$, $B_0 \subseteq B$, and the set of saddle points of $L$ on $A \times B$ equals $A_0 \times B_0$:

$$\{(u, p) \in E \times F \mid u \in A,\; p \in B,\; \forall x \in A,\; \forall y \in B,\; L(u, y) \le L(x, p)\} = A_0 \times B_0.$$

## Why it matters

Factoring the saddle-point set as a rectangle $A_0 \times B_0$ lets primal and dual optimal components be analyzed independently—in particular, convexity and uniqueness can be proved separately for $A_0$ and $B_0$.

## Proof idea

The inclusion into $A_0 \times B_0$ is immediate from the definition of projections. Conversely, if $(u, p_1)$ and $(u_2, p)$ are saddle points in $A \times B$, the exchange property (`IsSaddlePointOn.swap_left`) gives $L(u, y) \le L(u, p_1) \le L(u_2, p_1) \le L(u_2, p) \le L(x, p)$ for all $x \in A$ and $y \in B$, so $(u, p)$ is a saddle point.

## Fidelity

This is Ekeland and Témam (1999), Chapter VI, Section 1, Proposition 1.4, printed p. 168. The Lean statement generalizes the codomain from $\mathbb{R}$ to any preordered type $\beta$. Mathlib's `IsSaddlePointOn A B L u p` does not bundle $u \in A$ and $p \in B$, so domain membership is stated explicitly in the set comprehensions. Defining $A_0$ and $B_0$ explicitly as the projections ensures $A_0 = B_0 = \emptyset$ when no saddle point exists. Vacuity check: holds for arbitrary $A, B, L$ with no extra hypotheses; if no saddle point exists both sides are empty, and if one exists the rectangle is nonempty.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.SaddlePoints`

**Lean:** `AnalysisBase.Convex.saddlePointSet_eq_prod`, in `AnalysisBase.Convex.SaddlePoints`

```lean
AnalysisBase.Convex.saddlePointSet_eq_prod.{u_1, u_2, u_3} {E : Type u_1} {F : Type u_2}
  {β : Type u_3} [Preorder β] {A : Set E} {B : Set F} (L : E → F → β) :
  have A₀ := {u | u ∈ A ∧ ∃ p ∈ B, IsSaddlePointOn A B L u p};
  have B₀ := {p | p ∈ B ∧ ∃ u ∈ A, IsSaddlePointOn A B L u p};
  A₀ ⊆ A ∧ B₀ ⊆ B ∧ {q | q.1 ∈ A ∧ q.2 ∈ B ∧ IsSaddlePointOn A B L q.1 q.2} = A₀ ×ˢ B₀
```

**Proof record:** [[Saddle-Point-Set-Eq-Prod.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

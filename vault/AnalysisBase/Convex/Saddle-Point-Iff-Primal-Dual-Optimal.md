---
type: "theorem"
title: "Saddle points and primal-dual optimality"
summary: "A feasible pair is a saddle point exactly when both coordinates are optimal and the primal and dual values agree."
tags: ["analysis", "convexity", "minimax"]
aliases: []
lean: ["AnalysisBase.Convex.isSaddlePointOn_iff_primal_dual_optimal"]
challenge: "Challenges.AnalysisBase.Convex.Minimax"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $E$ and $F$ be sets, let $\beta$ be a complete linear order, and let
$A \subseteq E$, $B \subseteq F$, and $L : E \times F \to \beta$. Fix $a \in A$ and $b \in B$.
All suprema and infima below are taken in $\beta$. The pair $(a,b)$ is a saddle point, meaning
$$
L(a,y) \le L(a,b) \le L(x,b)
\qquad\text{for every }x\in A\text{ and }y\in B,
$$
if and only if all three equalities hold:
$$
\begin{aligned}
\sup_{y\in B} L(a,y) &= \inf_{x\in A}\sup_{y\in B} L(x,y),\\
\inf_{x\in A} L(x,b) &= \sup_{y\in B}\inf_{x\in A} L(x,y),\\
\inf_{x\in A}\sup_{y\in B} L(x,y) &= \sup_{y\in B}\inf_{x\in A} L(x,y).
\end{aligned}
$$
These express primal optimality of $a$, dual optimality of $b$, and equality of the primal and
dual values, respectively. No topology or vector-space structure is assumed.

## Why it matters

This separates saddle-point existence into optimality of each coordinate and equality of the
two optimization values. It connects the saddle-point conclusion in [[Von-Neumann-Minimax]]
with the equality of values in [[Sion-Minimax]].

## Proof idea

At a saddle point, the supremum of the row and the infimum of the column both equal $L(a,b)$,
as do the min-sup and max-inf values. Conversely, the three equalities identify the row
supremum with the column infimum, which bounds every $L(a,y)$ above by every $L(x,b)$.
The proof combines Mathlib's `isSaddlePointOn_iff`, `isSaddlePointOn_value`, and
`isSaddlePointOn_iff'`.

## Fidelity

Ekeland and Témam (1999), Chapter VI, Definition 1.1, printed p. 166, and Proposition 1.2,
printed p. 167, give the saddle-point and attained minimax characterizations; Section 3.1,
printed p. 179, equations (3.15)-(3.16), describes the associated primal and dual problems.
The source takes a real-valued function on the product of two arbitrary sets. Lean takes a
function on an ambient product and restricts all conditions to $A\times B$; it isolates the
three optimality/value equalities for a specified feasible pair. It generalizes the payoff
to an arbitrary complete linear order and requires no linear or topological structure on
the two sets. In particular, the extended real line is
allowed; the real line itself is not a complete linear order. Completeness makes every
displayed supremum and infimum available without boundedness hypotheses.

Mathlib's `IsSaddlePointOn` means $L(a,y)\le L(x,b)$ for all feasible $x,y$ and does not itself
include membership of $a,b$. The explicit hypotheses $a\in A$ and $b\in B$ make that predicate
equivalent to the two saddle inequalities printed above. All definitions in the signature
are from Mathlib; no project definition is used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Minimax`

**Lean:** `AnalysisBase.Convex.isSaddlePointOn_iff_primal_dual_optimal`, in `AnalysisBase.Convex.Minimax`

```lean
AnalysisBase.Convex.isSaddlePointOn_iff_primal_dual_optimal.{u_1, u_2, u_3} {E : Type u_1}
  {F : Type u_2} {β : Type u_3} [CompleteLinearOrder β] {A : Set E} {B : Set F} (L : E → F → β)
  {a : E} (ha : a ∈ A) {b : F} (hb : b ∈ B) :
  IsSaddlePointOn A B L a b ↔
    ⨆ y ∈ B, L a y = ⨅ x ∈ A, ⨆ y ∈ B, L x y ∧
      ⨅ x ∈ A, L x b = ⨆ y ∈ B, ⨅ x ∈ A, L x y ∧ ⨅ x ∈ A, ⨆ y ∈ B, L x y = ⨆ y ∈ B, ⨅ x ∈ A, L x y
```

**Proof record:** [[Saddle-Point-Iff-Primal-Dual-Optimal.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

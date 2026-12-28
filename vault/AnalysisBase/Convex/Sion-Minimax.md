---
type: "theorem"
title: "Sion's minimax theorem"
summary: "Semicontinuity and quasiconvexity-quasiconcavity give minimax equality when the minimizing set is nonempty and compact."
tags: ["analysis", "convexity", "minimax"]
aliases: []
lean: ["AnalysisBase.Convex.sion_minimax"]
challenge: "Challenges.AnalysisBase.Convex.Minimax"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $E$ and $F$ be real topological vector spaces, with no Hausdorff assumption. Let
$A\subseteq E$ be a nonempty compact convex set, let $B\subseteq F$ be convex, and let
$L:E\times F\to\mathbb{R}$. The set $B$ may be empty and is not required to be compact.
Assume that for every $y\in B$ the function $x\mapsto L(x,y)$ is lower semicontinuous and
quasiconvex on $A$, and that for every $x\in A$ the function $y\mapsto L(x,y)$ is upper
semicontinuous and quasiconcave on $B$. Here semicontinuity is relative to the indicated set;
quasiconvexity means that every sublevel set in $A$ is convex, and quasiconcavity means that
every superlevel set in $B$ is convex.

Regarding each value of $L$ as an element of $\overline{\mathbb{R}}=[-\infty,+\infty]$,
and taking all suprema and infima in this complete linear order, one has
$$
\inf_{x\in A}\sup_{y\in B} L(x,y)
=\sup_{y\in B}\inf_{x\in A} L(x,y).
$$
The convention $\sup\varnothing=-\infty$ applies; if $B=\varnothing$, both sides are
$-\infty$.

## Why it matters

This permits exchanging minimization and maximization when only one feasible set is compact
and convexity of the payoff is weakened to quasiconvexity. The extended-real formulation
also covers unbounded optimization values.

## Proof idea

Embed the real payoff into the extended real line. This continuous order embedding preserves
the two semicontinuity properties and, by monotonicity, quasiconvexity and quasiconcavity.
Apply Mathlib's `Sion.minimax'` to the resulting extended-real payoff.

## Fidelity

The direct source is Maurice Sion, *On general minimax theorems* (1958), Corollary 3.3 as
printed immediately after Theorem 3.4, printed p. 174
([publisher PDF](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf)). With Sion's variables
$M=B$, $N=A$, and $f(y,x)=L(x,y)$, the semicontinuity and quasi-convexity hypotheses agree.
The source allows either convex space to be compact; Lean fixes the minimizing side $A$.
Lean specifies real topological vector spaces with continuous addition and scalar
multiplication, with no separation axiom. It explicitly assumes $A$ nonempty, allows $B$
empty, and places the equality in `EReal`; the source does not explicitly discuss the
empty-set convention. This declaration asserts equality of values, without an attainment
or saddle-point conclusion.

Ekeland and Témam (1999), Chapter VI, Orientation, printed p. 165, equations (0.3)-(0.4),
discusses minimax values. Section 2.2, Proposition 2.3, printed p. 175, is a related
convex-concave result, not the full quasiconvex-quasiconcave theorem. Under the standing
reflexive-Banach, closed-convex, nonempty-set assumptions (1.13)-(1.16), printed p. 168,
it assumes boundedness of the minimizing set or an alternative coercivity condition, and
concludes equality with primal attainment. The Lean result instead uses compactness of $A$
in a general real topological vector space, weaker quasi-convexity hypotheses, and no
closedness or nonemptiness assumption on $B$; it includes neither that coercive alternative
nor an attainment claim.

The existing bibliography contains `Ekeland` but no entry for Sion's paper, so the missing
Sion key is omitted from `sources`. All definitions in the signature are from Mathlib;
no project definition is used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Minimax`

**Lean:** `AnalysisBase.Convex.sion_minimax`, in `AnalysisBase.Convex.Minimax`

```lean
AnalysisBase.Convex.sion_minimax.{u_1, u_2} {E : Type u_1} {F : Type u_2} [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace F]
  [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {A : Set E}
  {B : Set F} (L : E → F → ℝ) (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A) (hA_comp : IsCompact A)
  (hB_conv : Convex ℝ B) (hL_lsc : ∀ y ∈ B, LowerSemicontinuousOn (fun x => L x y) A)
  (hL_qconv : ∀ y ∈ B, QuasiconvexOn ℝ A fun x => L x y)
  (hL_usc : ∀ x ∈ A, UpperSemicontinuousOn (fun y => L x y) B)
  (hL_qconc : ∀ x ∈ A, QuasiconcaveOn ℝ B fun y => L x y) :
  ⨅ x ∈ A, ⨆ y ∈ B, ↑(L x y) = ⨆ y ∈ B, ⨅ x ∈ A, ↑(L x y)
```

**Proof record:** [[Sion-Minimax.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

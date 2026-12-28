---
type: "theorem"
title: "Von Neumann's minimax theorem"
summary: "A separately continuous convex-concave payoff on two nonempty compact convex sets has a saddle point."
tags: ["analysis", "convexity", "minimax"]
aliases: []
lean: ["AnalysisBase.Convex.von_neumann_minimax"]
challenge: "Challenges.AnalysisBase.Convex.Minimax"
sources: ["Ekeland"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $E$ and $F$ be real topological vector spaces, with no Hausdorff assumption. Let
$A\subseteq E$ and $B\subseteq F$ be nonempty compact convex sets, and let
$L:E\times F\to\mathbb{R}$. Assume that for every $y\in B$ the function $x\mapsto L(x,y)$
is convex and continuous on $A$, and that for every $x\in A$ the function $y\mapsto L(x,y)$
is concave and continuous on $B$. Then there exist $a\in A$ and $b\in B$ such that
$$
L(a,y)\le L(a,b)\le L(x,b)
\qquad\text{for every }x\in A\text{ and }y\in B.
$$
Thus $(a,b)$ is a saddle point of $L$ on $A\times B$.

## Why it matters

Compactness on both sides produces an actual pair of optimal strategies. This provides a
basic saddle-point existence result for convex optimization and variational formulations.

## Proof idea

Separate continuity gives lower semicontinuity in the minimizing variable and upper
semicontinuity in the maximizing variable. Convexity and concavity imply quasiconvexity and
quasiconcavity. Mathlib's `Sion.exists_isSaddlePointOn` then supplies the saddle point using
nonemptiness and compactness of both sets.

## Fidelity

Ekeland and Témam (1999), Chapter VI, Section 2.1, Proposition 2.1, printed p. 171, uses the
standing hypotheses (1.13)-(1.16), printed p. 168: reflexive Banach spaces, nonempty closed
convex sets, lower semicontinuity and convexity in the first variable, and upper
semicontinuity and concavity in the second. It assumes both sets bounded. Remark 2.1,
printed p. 174, extends the saddle-point result to compact convex sets in separated
topological vector spaces.

The Lean statement follows the compact-set formulation of that remark, with a real-valued
payoff defined on the ambient product. It assumes separate continuity, which is stronger
than the source's one-sided semicontinuity, and does not assume Hausdorffness, local
convexity, a norm, or reflexivity. It makes compactness explicit rather than deducing weak
compactness from bounded closed convex sets in reflexive Banach spaces. The source also
displays the extremal-value identity (2.2), whereas this declaration concludes saddle-point
existence. Its membership conditions make Mathlib's `IsSaddlePointOn` equivalent to the
displayed inequalities. All definitions in the signature are from Mathlib.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Minimax`

**Lean:** `AnalysisBase.Convex.von_neumann_minimax`, in `AnalysisBase.Convex.Minimax`

```lean
AnalysisBase.Convex.von_neumann_minimax.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
  {A : Set E} {B : Set F} (L : E → F → ℝ) (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A)
  (hA_comp : IsCompact A) (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B) (hB_comp : IsCompact B)
  (hL_conv : ∀ y ∈ B, ConvexOn ℝ A fun x => L x y) (hL_conc : ∀ x ∈ A, ConcaveOn ℝ B fun y => L x y)
  (hL_cont_x : ∀ y ∈ B, ContinuousOn (fun x => L x y) A)
  (hL_cont_y : ∀ x ∈ A, ContinuousOn (fun y => L x y) B) :
  ∃ a ∈ A, ∃ b ∈ B, IsSaddlePointOn A B L a b
```

**Proof record:** [[Von-Neumann-Minimax.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

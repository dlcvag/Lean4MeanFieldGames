---
type: "theorem"
title: "Strong Lagrangian duality for cone-constrained convex optimization"
summary: "Under Slater's interior condition for a closed convex cone, the cone-constrained convex program equals the minimax of its Lagrangian, has zero duality gap, and attains its dual supremum."
tags: ["analysis", "convex-analysis", "duality", "cone-constraints", "lagrangian"]
aliases: []
lean: ["AnalysisBase.Convex.cone_constrained_lagrangian_strong_duality"]
challenge: "Challenges.AnalysisBase.Convex.PerturbationLagrangian"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, let $A \subseteq V$ be nonempty, closed, and convex, and let $C \subseteq Y$ be a nonempty closed convex cone ($t y \in C$ for all $y \in C$ and $t \ge 0$) with dual cone $C^* := \{ p^* \in Y^* : \forall y \in C,\, 0 \le p^*(y) \}$.
Let $J : V \to \mathbb{R}$ be convex and lower semicontinuous on $A$, and let $B : V \to Y$ be $C$-convex on $A$ ($a B(u) + b B(v) - B(a u + b v) \in C$ for all $u, v \in A$ and $a, b \ge 0$ with $a + b = 1$) such that $u \mapsto p^*(B(u))$ is lower semicontinuous on $A$ for every $p^* \in C^*$.
Assume Slater's condition: there exists $u_0 \in A$ such that $-B(u_0) \in \operatorname{int} C$.
Define the Lagrangian $L(u, p^*) := J(u) + p^*(B(u))$.
Then in $\overline{\mathbb{R}}$:
- $\inf_{u \in A,\, -B(u) \in C} J(u) = \inf_{u \in A} \sup_{p^* \in C^*} L(u, p^*)$;
- $\inf_{u \in A} \sup_{p^* \in C^*} L(u, p^*) = \sup_{p^* \in C^*} \inf_{u \in A} L(u, p^*)$; and
- there exists $\bar{p}^* \in C^*$ such that $\inf_{u \in A} L(u, \bar{p}^*) = \sup_{p^* \in C^*} \inf_{u \in A} L(u, p^*)$.

## Why it matters

This theorem establishes zero duality gap and dual multiplier attainment for general cone-constrained convex programs on arbitrary (not necessarily reflexive or complete) normed spaces under Slater's condition.

## Proof idea

By Hahn–Banach separation for the closed convex cone $C$, $\sup_{p^* \in C^*} p^*(B(u))$ equals $0$ if $-B(u) \in C$ and $+\infty$ otherwise, giving the primal identity. If the primal infimum is $-\infty$, then $\bar{p}^* = 0 \in C^*$ attains $-\infty$ on both sides; otherwise apply Slater stability ([[Cone-Slater-Stability]]) to obtain a subgradient at $0$ of the perturbation value function, whose negation $\bar{p}^* \in C^*$ achieves strong duality and dual attainment.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter VI, §4.2, Proposition VI.4.2, printed p. 184 (eqs. (4.16)–(4.20)), under Chapter III §5 hypotheses (5.10)–(5.12), (5.24).

Proved for arbitrary real normed spaces $V$ and $Y$, without reflexivity or completeness, which is narrower than the source's locally convex setting (see the scope paragraph below); primal feasibility (5.13) is implied by Slater's condition, and finiteness of the primal infimum is not needed because the $-\infty$ case is handled directly by $\bar{p}^* = 0$.

Vacuity check: all infima and suprema are in `EReal` so infeasible or unbounded-below problems evaluate to $\top$ or $\bot$ rather than defaulting to `0 : ℝ`. No project-specific definition enters the statement.

**Scope: a restricted case of the source.** Ekeland and Témam state this result for dual pairs of real locally convex topological vector spaces, $(V,V^*)$ and $(Y,Y^*)$. This note proves only the specialization in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their full continuous duals, with the weak-$*$ topology as the dual-pair topology. It does not cover dual pairs whose topology is not normable, for example the product space $\mathbb{R}^{\mathbb{N}}$ paired with the finitely supported sequences, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

The source's cross-reference at the end of the proof on printed p. 184 reads "Proposition III.5.3", but pp. 66 to 68, where the hypotheses (5.10) to (5.12) and (5.24) are stated, contain Propositions 5.1 and 5.2 and Theorem 5.1; the reading used here is that those hypotheses are meant.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.PerturbationLagrangian`

**Lean:** `AnalysisBase.Convex.cone_constrained_lagrangian_strong_duality`, in `AnalysisBase.Convex.PerturbationLagrangian`

```lean
AnalysisBase.Convex.cone_constrained_lagrangian_strong_duality.{u_1, u_2} {V : Type u_1}
  {Y : Type u_2} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : Set V} {C : Set Y} (J : V → ℝ) (B : V → Y) (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
  (hA_conv : Convex ℝ A) (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
  (hC_cone : ∀ y ∈ C, ∀ (t : ℝ), 0 ≤ t → t • y ∈ C) (hJ_conv : ConvexOn ℝ A J)
  (hJ_lsc : LowerSemicontinuousOn J A)
  (hB_conv :
    ∀ u ∈ A,
      ∀ v ∈ A, ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → a • B u + b • B v - B (a • u + b • v) ∈ C)
  (hB_lsc :
    ∀ (pStar : StrongDual ℝ Y),
      (∀ y ∈ C, 0 ≤ pStar y) → LowerSemicontinuousOn (fun u => pStar (B u)) A)
  (hSlater : ∃ u₀ ∈ A, -B u₀ ∈ interior C) :
  have CStar := {pStar | ∀ y ∈ C, 0 ≤ pStar y};
  have L := fun u pStar => J u + pStar (B u);
  ⨅ u ∈ {u | u ∈ A ∧ -B u ∈ C}, ↑(J u) = ⨅ u ∈ A, ⨆ pStar ∈ CStar, ↑(L u pStar) ∧
    ⨅ u ∈ A, ⨆ pStar ∈ CStar, ↑(L u pStar) = ⨆ pStar ∈ CStar, ⨅ u ∈ A, ↑(L u pStar) ∧
      ∃ pBar ∈ CStar, ⨅ u ∈ A, ↑(L u pBar) = ⨆ pStar ∈ CStar, ⨅ u ∈ A, ↑(L u pStar)
```

**Proof record:** [[Cone-Constrained-Lagrangian-Strong-Duality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

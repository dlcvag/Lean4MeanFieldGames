---
type: "theorem"
title: "Slice convexity and lower semicontinuity of the Lagrangian perturbation"
summary: "For every fixed primal point, the perturbation function associated with a Lagrangian is convex and lower semicontinuous in the perturbation variable."
tags: ["analysis", "convex-analysis", "duality", "lagrangian"]
aliases: []
lean: ["AnalysisBase.Convex.lagrangianPerturbation_convex_lsc_right"]
challenge: "Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ be a type, let $Y$ be a real normed space, let $A \subseteq V$ and $B \subseteq Y^*$ be subsets, let $L : V \to Y^* \to \mathbb{R}$, and let $u \in V$.
Let $\Phi(u, p)$ be the [[Lagrangian-Perturbation]] associated with $(A, B, L)$.
Then:
- $p \mapsto \Phi(u, p)$ has convex real epigraph $\{ (p, r) \in Y \times \mathbb{R} : \Phi(u, p) \le r \}$ in $Y \times \mathbb{R}$; and
- $p \mapsto \Phi(u, p)$ is lower semicontinuous on $Y$.

## Why it matters

Convexity and lower semicontinuity of each slice $p \mapsto \Phi(u, p)$ hold without any hypotheses on $A$, $B$, or $L$, providing the first structural ingredient for [[Lagrangian-Perturbation-Joint-Convex-LSC]].

## Proof idea

If $u \notin A$, then $\Phi(u, \cdot) \equiv +\infty$, whose real epigraph is empty (convex) and which is constant (lower semicontinuous). If $u \in A$, then $\Phi(u, p) = \sup_{p^* \in B} (p^*(p) + L(u, p^*))$ is a pointwise supremum of continuous affine functions on $Y$, hence lower semicontinuous with real epigraph equal to an intersection of closed convex half-spaces.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter VI, §4.1, Lemma VI.4.1, printed p. 182.

Using convexity of the real epigraph in $Y \times \mathbb{R}$ avoids `.toReal` distortion when $B = \emptyset$ (where $\Phi(u, \cdot) \equiv -\infty$).

Vacuity check: unconditional on $A, B, L$, with no degenerate `toReal` or division operations. The challenge `Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties` states the target independently. The definition `AnalysisBase.Convex.lagrangianPerturbation` now lives in `Spec/Convex/Lagrangian.lean`, since its move of 23 November 2026.

**Scope: a restricted case of the source.** Ekeland and Témam state this result for dual pairs of real locally convex topological vector spaces, $(V,V^*)$ and $(Y,Y^*)$. This note proves only the specialization in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their full continuous duals, with the weak-$*$ topology as the dual-pair topology. It does not cover dual pairs whose topology is not normable, for example the product space $\mathbb{R}^{\mathbb{N}}$ paired with the finitely supported sequences, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties`

**Lean:** `AnalysisBase.Convex.lagrangianPerturbation_convex_lsc_right`, in `AnalysisBase.Convex.PerturbationLagrangian`

```lean
AnalysisBase.Convex.lagrangianPerturbation_convex_lsc_right.{u_1, u_2} {V : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : Set V) (B : Set (StrongDual ℝ Y))
  (L : V → StrongDual ℝ Y → ℝ) (u : V) :
  Convex ℝ {q | AnalysisBase.Convex.lagrangianPerturbation A B L u q.1 ≤ ↑q.2} ∧
    LowerSemicontinuous (AnalysisBase.Convex.lagrangianPerturbation A B L u)
```

**Proof record:** [[Lagrangian-Perturbation-Convex-LSC-Right.proof]]

## Lean dependencies

- [[Lagrangian-Perturbation]]
<!-- generated:end -->

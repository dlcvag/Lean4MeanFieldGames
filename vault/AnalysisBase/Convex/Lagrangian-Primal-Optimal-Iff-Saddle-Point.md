---
type: "theorem"
title: "Primal optimality via Lagrangian saddle points under stability"
summary: "For a proper convex lower semicontinuous perturbation function whose primal problem is stable, a point is a primal solution if and only if it extends to a global saddle point of the Lagrangian."
tags: ["analysis", "convex-analysis", "duality", "lagrangian", "saddle-points"]
aliases: []
lean: ["AnalysisBase.Convex.primal_optimal_iff_exists_saddlePoint_of_stable"]
challenge: "Challenges.AnalysisBase.Convex.LagrangianProperties"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, and let $\Phi : V \times Y \to \overline{\mathbb{R}}$ be a [[Proper-Function]] that is lower semicontinuous on $V \times Y$ and whose real part is convex on $\{ z \in V \times Y : \Phi(z) < +\infty \}$.
Assume the primal problem is stable: the [[Subdifferential]] $\partial h(0)$ of $h(p) := \inf_{u \in V} \Phi(u, p)$ is nonempty in $Y^*$.
Let $L(u, p^*) := -\sup_{p \in Y} (p^*(p) - \Phi(u, p))$ be the [[Lagrangian-Of-Perturbed-Problem|Lagrangian]] of $\Phi$.
Then for any $\bar{u} \in V$,
$$
\Phi(\bar{u}, 0) = \inf_{u \in V} \Phi(u, 0)
$$
if and only if there exists $\bar{p}^* \in Y^*$ such that $(\bar{u}, \bar{p}^*)$ is a global saddle point of $L$ on $V \times Y^*$.

## Why it matters

Under stability (such as Slater's condition), this theorem guarantees the existence of a Lagrange multiplier $\bar{p}^* \in Y^*$ certifying any primal minimizer $\bar{u}$ via a saddle point of the Lagrangian.

## Proof idea

If $(\bar{u}, \bar{p}^*)$ is a saddle point of $L$, then [[Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal]] immediately implies $\Phi(\bar{u}, 0) = \inf_u \Phi(u, 0)$. Conversely, if $\bar{u}$ solves the primal problem, any $\bar{p}^* \in \partial h(0)$ solves the dual problem with zero duality gap $\inf \mathcal{P} = \sup \mathcal{P}^*$, so [[Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal]] shows that $(\bar{u}, \bar{p}^*)$ is a global saddle point of $L$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §3, Proposition III.3.2, printed pp. 57–58.

Stability is stated as `(subdifferential (fun p : Y => ⨅ u : V, Φ (u, p)) 0).Nonempty` (which includes finiteness of $h(0)$ by definition of [[Subdifferential]]).

Vacuity check: stability forces $\inf_{u \in V} \Phi(u, 0)$ to be a finite real number, so the primal optimality equation cannot hold vacuously at $\pm\infty$. The challenge `Challenges.AnalysisBase.Convex.LagrangianProperties` states the target independently. The definition `AnalysisBase.Convex.lagrangian` now lives in `Spec/Convex/Lagrangian.lean`, since its move of 23 November 2026.

**Scope: a restricted case of the source.** Ekeland and Témam state this result for dual pairs of real locally convex topological vector spaces, $(V,V^*)$ and $(Y,Y^*)$. This note proves only the specialization in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their full continuous duals, with the weak-$*$ topology as the dual-pair topology. It does not cover dual pairs whose topology is not normable, for example the product space $\mathbb{R}^{\mathbb{N}}$ paired with the finitely supported sequences, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LagrangianProperties`

**Lean:** `AnalysisBase.Convex.primal_optimal_iff_exists_saddlePoint_of_stable`, in `AnalysisBase.Convex.Lagrangian`

```lean
AnalysisBase.Convex.primal_optimal_iff_exists_saddlePoint_of_stable.{u_1, u_2} {V : Type u_1}
  {Y : Type u_2} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (Φ : V × Y → EReal) (hΦ : AnalysisBase.Convex.IsProper Φ)
  (hΦc : ConvexOn ℝ {z | Φ z < ⊤} fun z => (Φ z).toReal) (hΦl : LowerSemicontinuous Φ)
  (h_stable : (AnalysisBase.Convex.subdifferential (fun p => ⨅ u, Φ (u, p)) 0).Nonempty)
  (ubar : V) :
  Φ (ubar, 0) = ⨅ u, Φ (u, 0) ↔
    ∃ pstarbar, IsSaddlePointOn Set.univ Set.univ (AnalysisBase.Convex.lagrangian Φ) ubar pstarbar
```

**Proof record:** [[Lagrangian-Primal-Optimal-Iff-Saddle-Point.proof]]

## Lean dependencies

- [[Lagrangian-Of-Perturbed-Problem]]
- [[Proper-Function]]
- [[Subdifferential]]
<!-- generated:end -->

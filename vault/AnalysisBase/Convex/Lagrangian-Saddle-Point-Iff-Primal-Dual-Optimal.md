---
type: "theorem"
title: "Saddle points of the Lagrangian characterize primal-dual optimality"
summary: "For a proper convex lower semicontinuous perturbation function, a pair is a global saddle point of the Lagrangian if and only if its components solve the primal and dual problems with zero duality gap."
tags: ["analysis", "convex-analysis", "duality", "lagrangian", "saddle-points"]
aliases: []
lean: ["AnalysisBase.Convex.isSaddlePointOn_lagrangian_iff"]
challenge: "Challenges.AnalysisBase.Convex.LagrangianProperties"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, and let $\Phi : V \times Y \to \overline{\mathbb{R}}$ be a [[Proper-Function]] that is lower semicontinuous on $V \times Y$ and whose real part is convex on $\{ z \in V \times Y : \Phi(z) < +\infty \}$.
Let $L(u, p^*) := -\sup_{p \in Y} (p^*(p) - \Phi(u, p))$ be the [[Lagrangian-Of-Perturbed-Problem|Lagrangian]] of $\Phi$, and let $\Phi^*$ be the [[Fenchel-Conjugate]] of $\Phi$.
Then for any $\bar{u} \in V$ and $\bar{p}^* \in Y^*$, the pair $(\bar{u}, \bar{p}^*)$ is a global saddle point of $L$ on $V \times Y^*$ (meaning $L(\bar{u}, p^*) \le L(\bar{u}, \bar{p}^*) \le L(u, \bar{p}^*)$ for all $u \in V$ and $p^* \in Y^*$) if and only if:
- $\Phi(\bar{u}, 0) = \inf_{u \in V} \Phi(u, 0)$;
- $-\Phi^*(0, \bar{p}^*) = \sup_{p^* \in Y^*} (-\Phi^*(0, p^*))$; and
- $\inf_{u \in V} \Phi(u, 0) = \sup_{p^* \in Y^*} (-\Phi^*(0, p^*))$.

## Why it matters

This theorem translates primal-dual optimality with zero duality gap into a single saddle-point condition on the Lagrangian, forming the foundation for primal-dual algorithms and optimality systems.

## Proof idea

By the general saddle-point characterization on `Set.univ × Set.univ`, $(\bar{u}, \bar{p}^*)$ is a saddle point of $L$ if and only if $\bar{u}$ minimizes $u \mapsto \sup_{p^*} L(u, p^*)$, $\bar{p}^*$ maximizes $p^* \mapsto \inf_u L(u, p^*)$, and the minimax value equals the maximin value. Directly from the definition, $\inf_u L(u, p^*) = -\Phi^*(0, p^*)$; and by Fenchel–Moreau biconjugation applied to $p \mapsto \Phi(u, p)$ at $0$, $\sup_{p^*} L(u, p^*) = \Phi(u, 0)$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §3, Proposition III.3.1, printed p. 57.

Uses Mathlib's `IsSaddlePointOn Set.univ Set.univ (lagrangian Φ) ubar pstarbar`, which is equivalent to $L(\bar{u}, p^*) \le L(\bar{u}, \bar{p}^*) \le L(u, \bar{p}^*)$ for all $u, p^*$. Both properness and lower semicontinuity of $\Phi$ are essential (dropping lower semicontinuity breaks the equivalence).

Vacuity check: properness of $\Phi$ prevents $\Phi(\bar{u}, 0) = -\infty$ and $-\Phi^*(0, \bar{p}^*) = +\infty$, so equality of $\inf \mathcal{P}$ and $\sup \mathcal{P}^*$ forces the common optimal value to be finite. The challenge `Challenges.AnalysisBase.Convex.LagrangianProperties` states the target independently. The definition `AnalysisBase.Convex.lagrangian` now lives in `Spec/Convex/Lagrangian.lean`, since its move of 23 November 2026.

**Scope: a restricted case of the source.** Ekeland and Témam state this result for dual pairs of real locally convex topological vector spaces, $(V,V^*)$ and $(Y,Y^*)$. This note proves only the specialization in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their full continuous duals, with the weak-$*$ topology as the dual-pair topology. It does not cover dual pairs whose topology is not normable, for example the product space $\mathbb{R}^{\mathbb{N}}$ paired with the finitely supported sequences, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LagrangianProperties`

**Lean:** `AnalysisBase.Convex.isSaddlePointOn_lagrangian_iff`, in `AnalysisBase.Convex.Lagrangian`

```lean
AnalysisBase.Convex.isSaddlePointOn_lagrangian_iff.{u_1, u_2} {V : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (Φ : V × Y → EReal) (hΦ : AnalysisBase.Convex.IsProper Φ)
  (hΦc : ConvexOn ℝ {z | Φ z < ⊤} fun z => (Φ z).toReal) (hΦl : LowerSemicontinuous Φ) (ubar : V)
  (pstarbar : StrongDual ℝ Y) :
  IsSaddlePointOn Set.univ Set.univ (AnalysisBase.Convex.lagrangian Φ) ubar pstarbar ↔
    Φ (ubar, 0) = ⨅ u, Φ (u, 0) ∧
      -AnalysisBase.Convex.conjugate Φ (ContinuousLinearMap.coprod 0 pstarbar) =
          ⨆ pstar, -AnalysisBase.Convex.conjugate Φ (ContinuousLinearMap.coprod 0 pstar) ∧
        ⨅ u, Φ (u, 0) =
          ⨆ pstar, -AnalysisBase.Convex.conjugate Φ (ContinuousLinearMap.coprod 0 pstar)
```

**Proof record:** [[Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Perturbed-Problem]]
- [[Proper-Function]]
<!-- generated:end -->

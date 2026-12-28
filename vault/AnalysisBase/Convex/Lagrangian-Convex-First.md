---
type: "theorem"
title: "Convexity of the Lagrangian in the primal variable"
summary: "When the perturbation function has convex real epigraph, the Lagrangian has convex real epigraph in the primal variable for every dual multiplier."
tags: ["analysis", "convex-analysis", "duality", "lagrangian"]
aliases: []
lean: ["AnalysisBase.Convex.lagrangian_convex_fst"]
challenge: "Challenges.AnalysisBase.Convex.LagrangianProperties"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces and let $\Phi : V \times Y \to \overline{\mathbb{R}}$ be convex, meaning that its real epigraph $\{ ((u, p), t) \in (V \times Y) \times \mathbb{R} : \Phi(u, p) \le t \}$ is convex.
Let $L(u, p^*) := -\sup_{p \in Y} (p^*(p) - \Phi(u, p))$ be the [[Lagrangian-Of-Perturbed-Problem|Lagrangian]] of $\Phi$.
Then for every $p^* \in Y^*$, the map $u \mapsto L(u, p^*)$ is convex, in the sense that its real epigraph
$$
\{ (u, t) \in V \times \mathbb{R} : L(u, p^*) \le t \}
$$
is a convex subset of $V \times \mathbb{R}$.

## Why it matters

Combined with [[Lagrangian-Concave-And-Upper-Semicontinuous]], this establishes that a convex perturbation function produces a convex-concave Lagrangian $L : V \times Y^* \to \overline{\mathbb{R}}$ suitable for saddle-point and minimax theory.

## Proof idea

Write $L(u, p^*) = \inf_{p \in Y} (\Phi(u, p) - p^*(p))$. Subtracting the linear term $p^*(p)$ preserves convexity of the real epigraph in $(V \times Y) \times \mathbb{R}$, and taking the infimum over $p \in Y$ preserves convexity of the real epigraph in $V \times \mathbb{R}$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §3, Lemma III.3.1 (second part, eq. (3.4)), printed p. 55.

Convexity of $\Phi$ and of $u \mapsto L(u, p^*)$ is stated via convexity of their real epigraphs in `(V × Y) × ℝ` and `V × ℝ` (Proposition I.2.1, printed p. 9). Even for proper convex $\Phi$, $u \mapsto L(u, p^*)$ can take $-\infty$, finite values, and $+\infty$ simultaneously, so `.toReal` convexity would be false because `(⊥ : EReal).toReal = 0`; the epigraph formulation handles all three regimes faithfully.

Vacuity check: no `toReal` or partial-function defaults occur. The challenge `Challenges.AnalysisBase.Convex.LagrangianProperties` states the target independently. The definition `AnalysisBase.Convex.lagrangian` now lives in `Spec/Convex/Lagrangian.lean`, since its move of 23 November 2026.

**Scope: a restricted case of the source.** Ekeland and Témam state this result for dual pairs of real locally convex topological vector spaces, $(V,V^*)$ and $(Y,Y^*)$. This note proves only the specialization in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their full continuous duals, with the weak-$*$ topology as the dual-pair topology. It does not cover dual pairs whose topology is not normable, for example the product space $\mathbb{R}^{\mathbb{N}}$ paired with the finitely supported sequences, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LagrangianProperties`

**Lean:** `AnalysisBase.Convex.lagrangian_convex_fst`, in `AnalysisBase.Convex.Lagrangian`

```lean
AnalysisBase.Convex.lagrangian_convex_fst.{u_1, u_2} {V : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (Φ : V × Y → EReal) (hΦc : Convex ℝ {z | Φ z.1 ≤ ↑z.2}) (pstar : StrongDual ℝ Y) :
  Convex ℝ {q | AnalysisBase.Convex.lagrangian Φ q.1 pstar ≤ ↑q.2}
```

**Proof record:** [[Lagrangian-Convex-First.proof]]

## Lean dependencies

- [[Lagrangian-Of-Perturbed-Problem]]
<!-- generated:end -->

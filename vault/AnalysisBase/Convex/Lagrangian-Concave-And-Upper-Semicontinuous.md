---
type: "theorem"
title: "Concavity and upper semicontinuity of the Lagrangian in the dual variable"
summary: "For any perturbation function, the Lagrangian is concave and upper semicontinuous in both the norm and weak-star topologies on the dual space."
tags: ["analysis", "convex-analysis", "duality", "lagrangian"]
aliases: []
lean: ["AnalysisBase.Convex.lagrangian_concave_and_upperSemicontinuous"]
challenge: "Challenges.AnalysisBase.Convex.LagrangianProperties"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, let $\Phi : V \times Y \to \overline{\mathbb{R}}$ be any function, and let $u \in V$.
Define the [[Lagrangian-Of-Perturbed-Problem|Lagrangian]] $L : V \to Y^* \to \overline{\mathbb{R}}$ by
$$
L(u, p^*) := -\sup_{p \in Y} \bigl(p^*(p) - \Phi(u, p)\bigr).
$$
Then:
- $p^* \mapsto L(u, p^*)$ is concave, in the sense that the real epigraph $\{ (p^*, t) \in Y^* \times \mathbb{R} : -L(u, p^*) \le t \}$ is a convex subset of $Y^* \times \mathbb{R}$;
- $p^* \mapsto L(u, p^*)$ is upper semicontinuous on $Y^*$ in the strong (norm) topology; and
- $p^* \mapsto L(u, p^*)$ is upper semicontinuous on $Y^*$ in the weak-$*$ topology.

## Why it matters

Concavity and weak-$*$ upper semicontinuity of $p^* \mapsto L(u, p^*)$ hold without any convexity or semicontinuity assumptions on $\Phi$, making the Lagrangian a concave-convex saddle function whenever $\Phi$ is convex ([[Lagrangian-Convex-First]]).

## Proof idea

By definition $-L(u, p^*) = \sup_{p \in Y} (p^*(p) - \Phi(u, p))$ is a pointwise supremum of affine functions, so its real epigraph is an intersection of convex sets (half-spaces, the whole space, or the empty set) and hence convex. Rewriting $L(u, p^*) = \inf_{p \in Y} (\Phi(u, p) - p^*(p))$ expresses $L(u, \cdot)$ as a pointwise infimum of weak-$*$ continuous (and constant $\pm\infty$) functions, giving weak-$*$ upper semicontinuity and hence norm upper semicontinuity.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §3, Lemma III.3.1 (first part, eq. (3.3) and Footnote 1), printed p. 55.

Concavity of an $\overline{\mathbb{R}}$-valued function is expressed via convexity of the real epigraph of $-L(u, \cdot)$ in $Y^* \times \mathbb{R}$ (Footnote 1, p. 55), which handles $\pm\infty$ values without distortion. Upper semicontinuity is stated for both `StrongDual ℝ Y` and `WeakDual ℝ Y`.

Vacuity check: holds for every $\Phi : V \times Y \to \overline{\mathbb{R}}$ with no degenerate `toReal` or division operations. The challenge `Challenges.AnalysisBase.Convex.LagrangianProperties` states the target independently. The definition `AnalysisBase.Convex.lagrangian` now lives in `Spec/Convex/Lagrangian.lean`, since its move of 23 November 2026.

**Scope: a restricted case of the source.** Ekeland and Témam state this result for dual pairs of real locally convex topological vector spaces, $(V,V^*)$ and $(Y,Y^*)$. This note proves only the specialization in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their full continuous duals, with the weak-$*$ topology as the dual-pair topology. It does not cover dual pairs whose topology is not normable, for example the product space $\mathbb{R}^{\mathbb{N}}$ paired with the finitely supported sequences, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LagrangianProperties`

**Lean:** `AnalysisBase.Convex.lagrangian_concave_and_upperSemicontinuous`, in `AnalysisBase.Convex.Lagrangian`

```lean
AnalysisBase.Convex.lagrangian_concave_and_upperSemicontinuous.{u_1, u_2} {V : Type u_1}
  {Y : Type u_2} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (Φ : V × Y → EReal) (u : V) :
  Convex ℝ {q | -AnalysisBase.Convex.lagrangian Φ u q.1 ≤ ↑q.2} ∧
    UpperSemicontinuous (AnalysisBase.Convex.lagrangian Φ u) ∧
      UpperSemicontinuous fun w => AnalysisBase.Convex.lagrangian Φ u (WeakDual.toStrongDual w)
```

**Proof record:** [[Lagrangian-Concave-And-Upper-Semicontinuous.proof]]

## Lean dependencies

- [[Lagrangian-Of-Perturbed-Problem]]
<!-- generated:end -->

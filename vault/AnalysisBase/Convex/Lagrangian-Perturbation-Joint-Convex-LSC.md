---
type: "theorem"
title: "Joint convexity and lower semicontinuity of the Lagrangian perturbation"
summary: "If A is closed and convex and L is convex and lower semicontinuous on A in its first variable, the associated perturbation function is jointly convex and lower semicontinuous."
tags: ["analysis", "convex-analysis", "duality", "lagrangian"]
aliases: []
lean: ["AnalysisBase.Convex.lagrangianPerturbation_convex_lsc"]
challenge: "Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, let $A \subseteq V$ be closed and convex, let $B \subseteq Y^*$ be a subset, and let $L : V \to Y^* \to \mathbb{R}$ satisfy that for every $p^* \in B$, $u \mapsto L(u, p^*)$ is convex and lower semicontinuous on $A$.
Let $\Phi(u, p)$ be the [[Lagrangian-Perturbation]] associated with $(A, B, L)$.
Then:
- $(u, p) \mapsto \Phi(u, p)$ has convex real epigraph $\{ ((u, p), r) \in (V \times Y) \times \mathbb{R} : \Phi(u, p) \le r \}$ in $(V \times Y) \times \mathbb{R}$; and
- $(u, p) \mapsto \Phi(u, p)$ is lower semicontinuous on $V \times Y$.

## Why it matters

Joint convexity and lower semicontinuity place $\Phi$ in $\Gamma_0(V \times Y)$ (whenever proper), enabling perturbation duality theorems to be applied to Lagrangian problems.

## Proof idea

For each $p^* \in B$, the function $(u, p) \mapsto p^*(p) + L(u, p^*)$ on $A \times Y$ (extended by $+\infty$ outside $A \times Y$) is convex and lower semicontinuous on $V \times Y$ since $A$ is closed and convex. Taking the pointwise supremum over $p^* \in B$ preserves both lower semicontinuity and convexity of the real epigraph.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter VI, §4.1, Lemma VI.4.2, printed p. 182 (eqs. (4.3)–(4.5)).

Equation (4.4) on p. 182 prints `∀ p* ∈ E` by typo; Lean uses `∀ pStar ∈ B`, matching the book's proof. Expressing convexity via the real epigraph in `(V × Y) × ℝ` handles $A = \emptyset$ and $B = \emptyset$ cleanly without `.toReal` junk values.

Vacuity check: all hypotheses are standard and satisfiable, and no partial functions or `.toReal` defaults appear. The challenge `Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties` states the target independently. The definition `AnalysisBase.Convex.lagrangianPerturbation` now lives in `Spec/Convex/Lagrangian.lean`, since its move of 23 November 2026.

**Scope: a restricted case of the source.** Ekeland and Témam state this result for dual pairs of real locally convex topological vector spaces, $(V,V^*)$ and $(Y,Y^*)$. This note proves only the specialization in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their full continuous duals, with the weak-$*$ topology as the dual-pair topology. It does not cover dual pairs whose topology is not normable, for example the product space $\mathbb{R}^{\mathbb{N}}$ paired with the finitely supported sequences, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties`

**Lean:** `AnalysisBase.Convex.lagrangianPerturbation_convex_lsc`, in `AnalysisBase.Convex.PerturbationLagrangian`

```lean
AnalysisBase.Convex.lagrangianPerturbation_convex_lsc.{u_1, u_2} {V : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Set V}
  {B : Set (StrongDual ℝ Y)} (L : V → StrongDual ℝ Y → ℝ) (hA_closed : IsClosed A)
  (hA_conv : Convex ℝ A) (hL_conv : ∀ pStar ∈ B, ConvexOn ℝ A fun u => L u pStar)
  (hL_lsc : ∀ pStar ∈ B, LowerSemicontinuousOn (fun u => L u pStar) A) :
  Convex ℝ {q | AnalysisBase.Convex.lagrangianPerturbation A B L q.1.1 q.1.2 ≤ ↑q.2} ∧
    LowerSemicontinuous fun x => AnalysisBase.Convex.lagrangianPerturbation A B L x.1 x.2
```

**Proof record:** [[Lagrangian-Perturbation-Joint-Convex-LSC.proof]]

## Lean dependencies

- [[Lagrangian-Perturbation]]
<!-- generated:end -->

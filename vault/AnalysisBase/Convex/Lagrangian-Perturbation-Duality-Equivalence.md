---
type: "theorem"
title: "Equivalence of perturbation duality and Lagrangian minimax duality"
summary: "When B is weak-star closed and convex and L is concave and weak-star upper semicontinuous on B, the primal and dual problems of the Lagrangian perturbation coincide with the minimax and maximin problems."
tags: ["analysis", "convex-analysis", "duality", "lagrangian"]
aliases: []
lean: ["AnalysisBase.Convex.lagrangianPerturbation_duality_eq"]
challenge: "Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, let $A \subseteq V$ be nonempty, let $B \subseteq Y^*$ be weak-$*$ closed and convex, and let $L : V \to Y^* \to \mathbb{R}$ satisfy that for every $u \in A$, $p^* \mapsto L(u, p^*)$ is concave on $B$ and weak-$*$ upper semicontinuous on $B$.
Let $\Phi(u, p)$ be the [[Lagrangian-Perturbation]] associated with $(A, B, L)$, and for $p^* \in Y^*$ let $\Phi^*(0, p^*)$ denote the [[Fenchel-Conjugate]] of $(u, p) \mapsto \Phi(u, p)$ at the functional $(u, p) \mapsto p^*(p)$.
Then in $\overline{\mathbb{R}}$:
- $\inf_{u \in V} \Phi(u, 0) = \inf_{u \in A} \sup_{p^* \in B} L(u, p^*)$;
- $-\Phi^*(0, p^*) = \inf_{u \in A} L(u, p^*)$ for every $p^* \in B$;
- $-\Phi^*(0, p^*) = -\infty$ for every $p^* \notin B$; and
- $\sup_{p^* \in Y^*} (-\Phi^*(0, p^*)) = \sup_{p^* \in B} \inf_{u \in A} L(u, p^*)$.

## Why it matters

This theorem proves that Ekeland–Témam's perturbation duality and Lagrangian minimax duality yield identical primal and dual optimization problems whenever the dual constraint set $B$ is weak-$*$ closed and convex and $L(u, \cdot)$ is concave and weak-$*$ upper semicontinuous.

## Proof idea

At $p = 0$, $\Phi(u, 0) = \sup_{p^* \in B} L(u, p^*)$ for $u \in A$ and $+\infty$ outside $A$, immediately giving the primal equality. For each $u \in A$, $\Phi(u, \cdot)$ is the Fenchel conjugate (in the $(Y, Y^*)$ weak-$*$ pairing) of the proper convex weak-$*$ lower semicontinuous function $p^* \mapsto -L(u, p^*)$ extended by $+\infty$ outside $B$; by weak-$*$ Fenchel–Moreau biconjugation, $\sup_{p \in Y} (p^*(p) - \Phi(u, p))$ equals $-L(u, p^*)$ for $p^* \in B$ and $+\infty$ for $p^* \notin B$. Taking the supremum over $u \in A$ and negating yields the dual identities.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter VI, §4.1, Proposition VI.4.1, printed pp. 182–183 (eqs. (4.6)–(4.12)).

Because $(Y, Y^*)$ is placed in separating duality on p. 182, closedness of $B$ and upper semicontinuity of $L(u, \cdot)$ are stated in the weak-$*$ topology (`WeakDual ℝ Y`); on non-reflexive spaces, replacing weak-$*$ closedness with norm closedness makes the proposition false. Nonemptiness of $A$ (standing in Chapter VI, eq. (1.13)) rules out the degenerate case $A = B = \emptyset$, and the dual objective outside $B$ is stated explicitly as `⊥`.

Vacuity check: all suprema and infima are in `EReal`, avoiding real `iInf`/`iSup` defaults. The challenge `Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties` states the target independently. The definition `AnalysisBase.Convex.lagrangianPerturbation` now lives in `Spec/Convex/Lagrangian.lean`, since its move of 23 November 2026.

**Scope: a restricted case of the source.** Ekeland and Témam state this result for dual pairs of real locally convex topological vector spaces, $(V,V^*)$ and $(Y,Y^*)$. This note proves only the specialization in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their full continuous duals, with the weak-$*$ topology as the dual-pair topology. It does not cover dual pairs whose topology is not normable, for example the product space $\mathbb{R}^{\mathbb{N}}$ paired with the finitely supported sequences, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties`

**Lean:** `AnalysisBase.Convex.lagrangianPerturbation_duality_eq`, in `AnalysisBase.Convex.PerturbationLagrangian`

```lean
AnalysisBase.Convex.lagrangianPerturbation_duality_eq.{u_1, u_2} {V : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Set V}
  {B : Set (StrongDual ℝ Y)} (L : V → StrongDual ℝ Y → ℝ) (hA_ne : A.Nonempty)
  (hB_closed : IsClosed {p | WeakDual.toStrongDual p ∈ B}) (hB_conv : Convex ℝ B)
  (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B fun pStar => L u pStar)
  (hL_usc :
    ∀ u ∈ A,
      UpperSemicontinuousOn (fun p => L u (WeakDual.toStrongDual p))
        {p | WeakDual.toStrongDual p ∈ B}) :
  have Φ := fun q => AnalysisBase.Convex.lagrangianPerturbation A B L q.1 q.2;
  have dualObj := fun pStar =>
    -AnalysisBase.Convex.conjugate Φ (pStar ∘SL ContinuousLinearMap.snd ℝ V Y);
  ⨅ u, AnalysisBase.Convex.lagrangianPerturbation A B L u 0 = ⨅ u ∈ A, ⨆ pStar ∈ B, ↑(L u pStar) ∧
    (∀ pStar ∈ B, dualObj pStar = ⨅ u ∈ A, ↑(L u pStar)) ∧
      (∀ pStar ∉ B, dualObj pStar = ⊥) ∧ ⨆ pStar, dualObj pStar = ⨆ pStar ∈ B, ⨅ u ∈ A, ↑(L u pStar)
```

**Proof record:** [[Lagrangian-Perturbation-Duality-Equivalence.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Lagrangian-Perturbation]]
<!-- generated:end -->

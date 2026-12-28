---
type: "theorem"
title: "Continuity of a Lagrangian perturbation slice at zero via bounded superlevels"
summary: "A Lagrangian perturbation slice is finite and continuous at zero for some primal point if and only if all dual superlevel sets of L at some primal point in A are norm-bounded."
tags: ["analysis", "convex-analysis", "duality", "lagrangian"]
aliases: []
lean: ["AnalysisBase.Convex.lagrangianPerturbation_continuousAt_zero_iff"]
challenge: "Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ be a type, let $Y$ be a real normed space, let $A \subseteq V$ be a subset, let $B \subseteq Y^*$ be nonempty, weak-$*$ closed, and convex, and let $L : V \to Y^* \to \mathbb{R}$ satisfy that for every $u \in A$, $p^* \mapsto L(u, p^*)$ is concave on $B$ and weak-$*$ upper semicontinuous on $B$.
Let $\Phi(u, p)$ be the [[Lagrangian-Perturbation]] associated with $(A, B, L)$.
Then there exists $u_0 \in V$ such that $\Phi(u_0, 0) < +\infty$ and $p \mapsto \Phi(u_0, p)$ is continuous at $0 \in Y$ if and only if there exists $u_0 \in A$ such that for every $\rho \in \mathbb{R}$, the superlevel set
$$
\{ p^* \in B : \rho \le L(u_0, p^*) \}
$$
is norm-bounded in $Y^*$.

## Why it matters

This equivalence shows that the continuity qualification condition of perturbation duality (Proposition III.2.3) is identical to the dual coercivity / bounded-superlevel condition of minimax theory (Proposition VI.2.2).

## Proof idea

If $\Phi(u_0, 0) < +\infty$ and $\Phi(u_0, \cdot)$ is continuous at $0$, then $u_0 \in A$ and $\Phi(u_0, p) \le M$ on a ball $B(0, r) \subseteq Y$; for any $p^* \in B$ with $L(u_0, p^*) \ge \rho$, testing $p \in B(0, r)$ bounds $r \lVert p^* \rVert \le M - \rho$, so each superlevel set is bounded. Conversely, if every superlevel set of $L(u_0, \cdot)$ on $B$ is bounded, ray concavity and weak-$*$ upper semicontinuity yield an affine bound $L(u_0, p^*) \le M - \delta \lVert p^* \rVert$ on $B$, which bounds $\Phi(u_0, p) \le M$ on $B(0, \delta)$ and gives continuity at $0$ via local Lipschitz regularity of convex functions.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter VI, §4.1, Lemma VI.4.3, printed p. 183 (eqs. (4.13)–(4.14)).

Finiteness at $0$ (`lagrangianPerturbation A B L u₀ 0 < ⊤`) is stated explicitly because in `EReal`'s order topology a function identically $+\infty$ near $0$ is continuous at $0$; `B.Nonempty` (standing in Chapter VI, eq. (1.14)) excludes $\Phi(u_0, \cdot) \equiv -\infty$.

Vacuity check: all hypotheses are standard and consistent, and no partial functions or `.toReal` defaults appear. The challenge `Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties` states the target independently. The definition `AnalysisBase.Convex.lagrangianPerturbation` now lives in `Spec/Convex/Lagrangian.lean`, since its move of 23 November 2026.

**Scope: a restricted case of the source.** Ekeland and Témam state this result for dual pairs of real locally convex topological vector spaces, $(V,V^*)$ and $(Y,Y^*)$. This note proves only the specialization in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their full continuous duals, with the weak-$*$ topology as the dual-pair topology. It does not cover dual pairs whose topology is not normable, for example the product space $\mathbb{R}^{\mathbb{N}}$ paired with the finitely supported sequences, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

The proof of Lemma VI.4.3 on printed p. 183 refers to "Proposition I.4.3", but Section I.4 (printed pp. 16 to 20) ends with Proposition 4.2. The lemma is proved here without that reference.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.LagrangianPerturbationProperties`

**Lean:** `AnalysisBase.Convex.lagrangianPerturbation_continuousAt_zero_iff`, in `AnalysisBase.Convex.PerturbationLagrangian`

```lean
AnalysisBase.Convex.lagrangianPerturbation_continuousAt_zero_iff.{u_1, u_2} {V : Type u_1}
  {Y : Type u_2} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Set V} {B : Set (StrongDual ℝ Y)}
  (L : V → StrongDual ℝ Y → ℝ) (hB_ne : B.Nonempty)
  (hB_closed : IsClosed {p | WeakDual.toStrongDual p ∈ B}) (hB_conv : Convex ℝ B)
  (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B fun pStar => L u pStar)
  (hL_usc :
    ∀ u ∈ A,
      UpperSemicontinuousOn (fun p => L u (WeakDual.toStrongDual p))
        {p | WeakDual.toStrongDual p ∈ B}) :
  (∃ u₀,
      AnalysisBase.Convex.lagrangianPerturbation A B L u₀ 0 < ⊤ ∧
        ContinuousAt (AnalysisBase.Convex.lagrangianPerturbation A B L u₀) 0) ↔
    ∃ u₀ ∈ A, ∀ (ρ : ℝ), Bornology.IsBounded {pStar | pStar ∈ B ∧ ρ ≤ L u₀ pStar}
```

**Proof record:** [[Lagrangian-Perturbation-Continuity-Iff-Bounded-Superlevels.proof]]

## Lean dependencies

- [[Lagrangian-Perturbation]]
<!-- generated:end -->

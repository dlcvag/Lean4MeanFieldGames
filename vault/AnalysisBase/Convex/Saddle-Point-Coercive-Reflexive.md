---
type: "theorem"
title: "Coercive saddle-point theorem in reflexive spaces"
summary: "A convex-concave semicontinuous function on nonempty closed convex subsets of reflexive spaces with pointwise coercivity in both variables admits a saddle point."
tags: ["analysis", "convex-analysis", "minimax", "saddle-points"]
aliases: []
lean: ["AnalysisBase.Convex.exists_isSaddlePointOn_of_coercive"]
challenge: "Challenges.AnalysisBase.Convex.MinimaxCoercive"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Z$ be reflexive real normed spaces (meaning the canonical embeddings $V \to V^{**}$ and $Z \to Z^{**}$ are surjective), and let $A \subseteq V$ and $B \subseteq Z$ be nonempty closed convex subsets.
Let $L : V \to Z \to \mathbb{R}$ satisfy:
- for every $p \in B$, $u \mapsto L(u, p)$ is convex and lower semicontinuous on $A$;
- for every $u \in A$, $p \mapsto L(u, p)$ is concave and upper semicontinuous on $B$;
- there exists $p_0 \in B$ such that for every $M \in \mathbb{R}$ there exists $R \in \mathbb{R}$ with $L(u, p_0) > M$ whenever $u \in A$ and $\lVert u \rVert > R$;
- there exists $u_0 \in A$ such that for every $M \in \mathbb{R}$ there exists $R \in \mathbb{R}$ with $L(u_0, p) < M$ whenever $p \in B$ and $\lVert p \rVert > R$.

Then there exist $\bar{u} \in A$ and $\bar{p} \in B$ such that $(\bar{u}, \bar{p})$ is a saddle point of $L$ on $A \times B$ ($L(\bar{u}, p) \le L(\bar{u}, \bar{p}) \le L(u, \bar{p})$ for all $u \in A$, $p \in B$), and in $\overline{\mathbb{R}}$,
$$
L(\bar{u}, \bar{p})
= \inf_{u \in A} \sup_{p \in B} L(u, p)
= \sup_{p \in B} \inf_{u \in A} L(u, p).
$$

## Why it matters

This is the fundamental saddle-point existence theorem on unbounded domains in reflexive Banach spaces, removing compactness of $A$ and $B$ via coercivity and serving as the building block for [[Minimax-One-Sided-Coercive]] and [[Saddle-Point-Weak-Coercive-Reflexive]].

## Proof idea

Truncate $A$ and $B$ to increasing closed balls $A_n = A \cap \overline{B}(0, R_0 + n)$ and $B_n = B \cap \overline{B}(0, R_0 + n)$ containing $u_0$ and $p_0$. On each bounded pair $(A_n, B_n)$, weak compactness in reflexive spaces and Sion's minimax theorem yield a saddle point $(u_n, p_n)$. The coercivity bounds force $(u_n)$ and $(p_n)$ to stay bounded; extracting weakly convergent subsequences via reflexivity and passing to the limit using weak lower/upper semicontinuity produces a global saddle point $(\bar{u}, \bar{p}) \in A \times B$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter VI, §2.1, Proposition VI.2.2, printed p. 173 (eqs. (2.10)–(2.12); standing hypotheses (1.13)–(1.16) on pp. 169–170).

Reflexive real normed spaces are automatically complete, so `[CompleteSpace]` is omitted without loss of hypothesis. Suprema and infima are stated in `EReal` so that unbounded sets do not trigger real-valued `iSup`/`iInf` default values.

Vacuity check: all hypotheses are standard and satisfiable; `IsSaddlePointOn A B L u_bar p_bar` together with `u_bar ∈ A`, `p_bar ∈ B` is the genuine saddle-point condition, and `EReal` suprema/infima have no junk defaults. No project-specific definition enters the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.MinimaxCoercive`

**Lean:** `AnalysisBase.Convex.exists_isSaddlePointOn_of_coercive`, in `AnalysisBase.Convex.MinimaxCoercive`

```lean
AnalysisBase.Convex.exists_isSaddlePointOn_of_coercive.{u_1, u_2} {V : Type u_1} {Z : Type u_2}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (hV : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ V))
  (hZ : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ Z)) {A : Set V} {B : Set Z}
  (L : V → Z → ℝ) (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
  (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
  (hL_conv : ∀ p ∈ B, ConvexOn ℝ A fun u => L u p)
  (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
  (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B fun p => L u p)
  (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B)
  (hcoer_u : ∃ p₀ ∈ B, ∀ (M : ℝ), ∃ R, ∀ u ∈ A, R < ‖u‖ → M < L u p₀)
  (hcoer_p : ∃ u₀ ∈ A, ∀ (M : ℝ), ∃ R, ∀ p ∈ B, R < ‖p‖ → L u₀ p < M) :
  ∃ u_bar ∈ A,
    ∃ p_bar ∈ B,
      IsSaddlePointOn A B L u_bar p_bar ∧
        ↑(L u_bar p_bar) = ⨅ u ∈ A, ⨆ p ∈ B, ↑(L u p) ∧
          ⨅ u ∈ A, ⨆ p ∈ B, ↑(L u p) = ⨆ p ∈ B, ⨅ u ∈ A, ↑(L u p)
```

**Proof record:** [[Saddle-Point-Coercive-Reflexive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

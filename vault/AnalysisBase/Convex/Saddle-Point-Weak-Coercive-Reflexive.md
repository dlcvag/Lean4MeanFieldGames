---
type: "theorem"
title: "Weakly coercive saddle-point theorem in reflexive spaces"
summary: "A convex-concave semicontinuous function on nonempty closed convex subsets of reflexive spaces admits a saddle point under pointwise coercivity in the first variable and infimal coercivity in the second."
tags: ["analysis", "convex-analysis", "minimax", "saddle-points"]
aliases: []
lean: ["AnalysisBase.Convex.exists_isSaddlePointOn_of_weak_coercive"]
challenge: "Challenges.AnalysisBase.Convex.MinimaxCoercive"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Z$ be reflexive real normed spaces, and let $A \subseteq V$ and $B \subseteq Z$ be nonempty closed convex subsets.
Let $L : V \to Z \to \mathbb{R}$ satisfy:
- for every $p \in B$, $u \mapsto L(u, p)$ is convex and lower semicontinuous on $A$;
- for every $u \in A$, $p \mapsto L(u, p)$ is concave and upper semicontinuous on $B$;
- either $A$ is bounded, or there exists $p_0 \in B$ such that for every $M \in \mathbb{R}$ there exists $R \in \mathbb{R}$ with $L(u, p_0) > M$ whenever $u \in A$ and $\lVert u \rVert > R$;
- either $B$ is bounded, or for every $M \in \mathbb{R}$ there exists $R \in \mathbb{R}$ such that $\inf_{u \in A} L(u, p) < M$ in $\overline{\mathbb{R}}$ whenever $p \in B$ and $\lVert p \rVert > R$.

Then there exist $\bar{u} \in A$ and $\bar{p} \in B$ such that $(\bar{u}, \bar{p})$ is a saddle point of $L$ on $A \times B$, and in $\overline{\mathbb{R}}$,
$$
L(\bar{u}, \bar{p})
= \inf_{u \in A} \sup_{p \in B} L(u, p)
= \sup_{p \in B} \inf_{u \in A} L(u, p).
$$

## Why it matters

Weakening dual coercivity from a single fixed $u_0 \in A$ to the infimal function $p \mapsto \inf_{u \in A} L(u, p)$ covers Lagrangians where no single primal point makes $L(u_0, \cdot)$ coercive while the dual objective remains coercive.

## Proof idea

Apply [[Minimax-One-Sided-Coercive]] to obtain $\bar{u} \in A$ attaining $\min_{u \in A} \sup_{p \in B} L(u, p) = \sup_{p \in B} \inf_{u \in A} L(u, p)$. The dual objective $g(p) := \inf_{u \in A} L(u, p)$ is concave, upper semicontinuous on $B$, and bounded above by $L(\bar{u}, p_0)$ (or finite at $p_0$), while the second coercivity hypothesis keeps maximizing sequences bounded in $B$; reflexivity of $Z$ yields a maximizer $\bar{p} \in B$ of $g$, and $(\bar{u}, \bar{p})$ is a saddle point.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter VI, §2.2, Proposition VI.2.4, printed pp. 176–177 (eqs. (2.36)–(2.39)).

Stating the infimal coercivity condition in `EReal` as `(⨅ u ∈ A, (L u p : EReal)) < (M : EReal)` handles both finite values below $M$ and $-\infty$ (`⊥`) without spurious finiteness assumptions.

Vacuity check: all suprema and infima are in `EReal`, avoiding real `iInf`/`iSup` defaults; all hypotheses are consistent and satisfiable. No project-specific definition enters the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.MinimaxCoercive`

**Lean:** `AnalysisBase.Convex.exists_isSaddlePointOn_of_weak_coercive`, in `AnalysisBase.Convex.MinimaxCoercive`

```lean
AnalysisBase.Convex.exists_isSaddlePointOn_of_weak_coercive.{u_1, u_2} {V : Type u_1} {Z : Type u_2}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (hV : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ V))
  (hZ : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ Z)) {A : Set V} {B : Set Z}
  (L : V → Z → ℝ) (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
  (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
  (hL_conv : ∀ p ∈ B, ConvexOn ℝ A fun u => L u p)
  (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
  (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B fun p => L u p)
  (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B)
  (hcoer_u : Bornology.IsBounded A ∨ ∃ p₀ ∈ B, ∀ (M : ℝ), ∃ R, ∀ u ∈ A, R < ‖u‖ → M < L u p₀)
  (hcoer_p : Bornology.IsBounded B ∨ ∀ (M : ℝ), ∃ R, ∀ p ∈ B, R < ‖p‖ → ⨅ u ∈ A, ↑(L u p) < ↑M) :
  ∃ u_bar ∈ A,
    ∃ p_bar ∈ B,
      IsSaddlePointOn A B L u_bar p_bar ∧
        ↑(L u_bar p_bar) = ⨅ u ∈ A, ⨆ p ∈ B, ↑(L u p) ∧
          ⨅ u ∈ A, ⨆ p ∈ B, ↑(L u p) = ⨆ p ∈ B, ⨅ u ∈ A, ↑(L u p)
```

**Proof record:** [[Saddle-Point-Weak-Coercive-Reflexive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

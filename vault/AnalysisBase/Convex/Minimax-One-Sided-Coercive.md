---
type: "theorem"
title: "One-sided coercive minimax theorem in reflexive spaces"
summary: "If a convex-concave semicontinuous function on nonempty closed convex subsets of reflexive spaces is bounded or coercive in the first variable, the minimax infimum is attained and equals the maximin supremum."
tags: ["analysis", "convex-analysis", "minimax"]
aliases: []
lean: ["AnalysisBase.Convex.minimax_min_sup_of_coercive_left"]
challenge: "Challenges.AnalysisBase.Convex.MinimaxCoercive"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Z$ be reflexive real normed spaces, and let $A \subseteq V$ and $B \subseteq Z$ be nonempty closed convex subsets.
Let $L : V \to Z \to \mathbb{R}$ satisfy:
- for every $p \in B$, $u \mapsto L(u, p)$ is convex and lower semicontinuous on $A$;
- for every $u \in A$, $p \mapsto L(u, p)$ is concave and upper semicontinuous on $B$;
- either $A$ is bounded, or there exists $p_0 \in B$ such that for every $M \in \mathbb{R}$ there exists $R \in \mathbb{R}$ with $L(u, p_0) > M$ whenever $u \in A$ and $\lVert u \rVert > R$.

Then there exists $\bar{u} \in A$ such that in $\overline{\mathbb{R}}$,
$$
\sup_{p \in B} L(\bar{u}, p)
= \inf_{u \in A} \sup_{p \in B} L(u, p)
= \sup_{p \in B} \inf_{u \in A} L(u, p).
$$

## Why it matters

Even without any boundedness or coercivity in the dual variable $p \in B$, one-sided coercivity suffices for zero duality gap and attainment of the primal minimax value, directly yielding [[Saddle-Point-Weak-Coercive-Reflexive]].

## Proof idea

Regularize $L$ quadratically in the second variable by $L_n(u, p) := L(u, p) - \frac{1}{n + 1} \lVert p \rVert^2$. Because every concave upper semicontinuous function on $B$ admits a continuous affine majorant, the quadratic term makes $p \mapsto L_n(u_0, p)$ coercive to $-\infty$ for every $n$, so [[Saddle-Point-Coercive-Reflexive]] gives a saddle point $(u_n, p_n)$ of $L_n$. Boundedness or coercivity in $u$ keeps $(u_n)$ bounded; passing to a weakly convergent subsequence $u_{n_k} \rightharpoonup \bar{u} \in A$ yields $\sup_{p \in B} L(\bar{u}, p) \le \sup_{p \in B} \inf_{u \in A} L(u, p)$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter VI, §2.2, Proposition VI.2.3, printed p. 175 (eqs. (2.26)–(2.27)).

The theorem statement matches Proposition VI.2.3 verbatim (with `EReal` suprema/infima to handle the case where the common value is $+\infty$). Note that the book's proof uses linear regularization $-\varepsilon \lVert p \rVert$, which fails to dominate linear growth of $L(u_0, p)$ for small $\varepsilon$; Lean's proof uses quadratic regularization $-\frac{1}{n+1}\lVert p \rVert^2$.

Vacuity check: `EReal` suprema and infima handle $+\infty$ faithfully without defaulting to $0$; all hypotheses are consistent and standard. No project-specific definition enters the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.MinimaxCoercive`

**Lean:** `AnalysisBase.Convex.minimax_min_sup_of_coercive_left`, in `AnalysisBase.Convex.MinimaxCoercive`

```lean
AnalysisBase.Convex.minimax_min_sup_of_coercive_left.{u_1, u_2} {V : Type u_1} {Z : Type u_2}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (hV : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ V))
  (hZ : Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ Z)) {A : Set V} {B : Set Z}
  (L : V → Z → ℝ) (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
  (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
  (hL_conv : ∀ p ∈ B, ConvexOn ℝ A fun u => L u p)
  (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
  (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B fun p => L u p)
  (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B)
  (hcoer_u : Bornology.IsBounded A ∨ ∃ p₀ ∈ B, ∀ (M : ℝ), ∃ R, ∀ u ∈ A, R < ‖u‖ → M < L u p₀) :
  ∃ u_bar ∈ A,
    ⨆ p ∈ B, ↑(L u_bar p) = ⨅ u ∈ A, ⨆ p ∈ B, ↑(L u p) ∧
      ⨅ u ∈ A, ⨆ p ∈ B, ↑(L u p) = ⨆ p ∈ B, ⨅ u ∈ A, ↑(L u p)
```

**Proof record:** [[Minimax-One-Sided-Coercive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

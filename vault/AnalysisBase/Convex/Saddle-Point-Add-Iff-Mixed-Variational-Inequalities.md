---
type: "theorem"
title: "Mixed Variational Inequality Characterization of Saddle Points for L = M + N"
summary: "A pair (u_bar, p_bar) in A x B is a saddle point of M + N, where M is convex-concave and Gateaux-differentiable and N is convex-concave, if and only if it satisfies the primal and dual mixed variational inequalities."
tags: ["analysis", "convex", "saddle-points", "variational-inequalities"]
aliases: ["Proposition VI.1.7"]
lean: ["AnalysisBase.Convex.isSaddlePointOn_add_iff_mixed_variational_inequalities"]
challenge: "Challenges.AnalysisBase.Convex.SaddlePoints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Z$ be real normed spaces, let $A \subseteq V$ and $B \subseteq Z$ be convex subsets, and let $M, N : V \to Z \to \mathbb{R}$. Suppose that:
- for every $p \in B$, $u \mapsto M(u, p)$ is convex on $A$, $u \mapsto N(u, p)$ is convex on $A$, and there exists $M_u' : V \to Z \to V^*$ such that for all $u \in A$ and $v \in V$, the directional derivative of $t \mapsto M(u + t v, p)$ at $0$ is $\langle M_u'(u, p), v \rangle$;
- for every $u \in A$, $p \mapsto M(u, p)$ is concave on $B$, $p \mapsto N(u, p)$ is concave on $B$, and there exists $M_p' : V \to Z \to Z^*$ such that for all $p \in B$ and $q \in Z$, the directional derivative of $t \mapsto M(u, p + t q)$ at $0$ is $\langle M_p'(u, p), q \rangle$.

Then for $(\bar{u}, \bar{p}) \in A \times B$, $(\bar{u}, \bar{p})$ is a saddle point of $L(u, p) = M(u, p) + N(u, p)$ on $A \times B$ if and only if

$$\langle M_u'(\bar{u}, \bar{p}), u - \bar{u} \rangle + N(u, \bar{p}) - N(\bar{u}, \bar{p}) \ge 0 \quad \text{for all } u \in A$$

and

$$\langle M_p'(\bar{u}, \bar{p}), p - \bar{p} \rangle + N(\bar{u}, p) - N(\bar{u}, \bar{p}) \le 0 \quad \text{for all } p \in B.$$

## Why it matters

Many saddle-point problems in convex optimization and PDEs split into a smooth coupling term $M$ and a nonsmooth convex–concave term $N$; this proposition gives the exact first-order optimality conditions without requiring differentiability of $N$.

## Proof idea

Split the saddle-point condition for $M + N$ into minimizing $u \mapsto M(u, \bar{p}) + N(u, \bar{p})$ on $A$ and minimizing $p \mapsto -M(\bar{u}, p) - N(\bar{u}, p)$ on $B$, and apply the mixed variational inequality characterization for sums of convex functions (`isMinOn_add_iff_mixed_variational_inequality`) to each problem.

## Fidelity

This is Ekeland and Témam (1999), Chapter VI, Section 1, Proposition 1.7, printed pp. 170–171, equations (1.21)–(1.24), renaming the book's $\ell$ and $m$ to $M$ and $N$. It corrects two misprints in the printed equations on p. 170: equation (1.23) prints $+ m(u, \bar{p}) - m(u, \bar{p}) \ge 0$ instead of $+ m(u, \bar{p}) - m(\bar{u}, \bar{p}) \ge 0$, and equation (1.24) prints both a stray $u$ and the wrong sign on the $m$-difference (which fails for $\ell = 0$, $m(u, p) = -p^2$ at $(0, 0)$). Gâteaux differentiability of $M$ is expressed with `HasDerivAt` at $0$ and explicit `StrongDual` witnesses rather than `fderiv`. Vacuity check: satisfied by $M(u, p) = u p$, $N(u, p) = \lvert u \rvert - \lvert p \rvert$ on $\mathbb{R} \times \mathbb{R}$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.SaddlePoints`

**Lean:** `AnalysisBase.Convex.isSaddlePointOn_add_iff_mixed_variational_inequalities`, in `AnalysisBase.Convex.SaddlePoints`

```lean
AnalysisBase.Convex.isSaddlePointOn_add_iff_mixed_variational_inequalities.{u_1, u_2} {V : Type u_1}
  {Z : Type u_2} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A : Set V} {B : Set Z} (hA : Convex ℝ A) (hB : Convex ℝ B) (M N : V → Z → ℝ)
  (hM_conv : ∀ p ∈ B, ConvexOn ℝ A fun u => M u p) (hM_conc : ∀ u ∈ A, ConcaveOn ℝ B fun p => M u p)
  {Mu' : V → Z → StrongDual ℝ V}
  (hMu : ∀ p ∈ B, ∀ u ∈ A, ∀ (v : V), HasDerivAt (fun t => M (u + t • v) p) ((Mu' u p) v) 0)
  {Mp' : V → Z → StrongDual ℝ Z}
  (hMp : ∀ u ∈ A, ∀ p ∈ B, ∀ (q : Z), HasDerivAt (fun t => M u (p + t • q)) ((Mp' u p) q) 0)
  (hN_conv : ∀ p ∈ B, ConvexOn ℝ A fun u => N u p) (hN_conc : ∀ u ∈ A, ConcaveOn ℝ B fun p => N u p)
  {ubar : V} (hu : ubar ∈ A) {pbar : Z} (hp : pbar ∈ B) :
  IsSaddlePointOn A B (fun u p => M u p + N u p) ubar pbar ↔
    (∀ u ∈ A, 0 ≤ (Mu' ubar pbar) (u - ubar) + N u pbar - N ubar pbar) ∧
      ∀ p ∈ B, (Mp' ubar pbar) (p - pbar) + N ubar p - N ubar pbar ≤ 0
```

**Proof record:** [[Saddle-Point-Add-Iff-Mixed-Variational-Inequalities.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

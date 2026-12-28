---
type: "theorem"
title: "Equivalence of normality with solvability and stability in duality"
summary: "For a proper convex lower semicontinuous perturbation function, normality and solvability of both primal and dual problems is equivalent to stability of both, and to primal stability with primal solvability."
tags: ["analysis", "convex-analysis", "duality", "perturbation"]
aliases: []
lean: ["AnalysisBase.Convex.normal_solvable_iff_stable"]
challenge: "Challenges.AnalysisBase.Convex.Lagrangian"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, and let $\Phi : V \times Y \to \overline{\mathbb{R}}$ be a [[Proper-Function]] that is lower semicontinuous on $V \times Y$ and whose real part is convex on $\{ z \in V \times Y : \Phi(z) < +\infty \}$.
Define the primal perturbation value function $h : Y \to \overline{\mathbb{R}}$ by $h(p) := \inf_{u \in V} \Phi(u, p)$, and the dual perturbation value function $k : V^* \to \overline{\mathbb{R}}$ by
$$
k(u^*) := \inf_{p^* \in Y^*} \Phi^*(u^*, p^*),
$$
where $\Phi^*$ is the [[Fenchel-Conjugate]] of $\Phi$ and $(u^*, p^*)$ acts on $V \times Y$ by $(u, p) \mapsto u^*(u) + p^*(p)$.
Consider the following properties:
- primal normality: $h(0) \in \mathbb{R}$ and $h$ is lower semicontinuous at $0 \in Y$;
- dual normality: $k(0) \in \mathbb{R}$ and $k$ is weak-$*$ lower semicontinuous at $0 \in V^*$;
- primal solvability: there exists $\bar{u} \in V$ such that $\Phi(\bar{u}, 0) = h(0)$;
- dual solvability: there exists $\bar{p}^* \in Y^*$ such that $-\Phi^*(0, \bar{p}^*) = -k(0)$;
- primal stability: the [[Subdifferential]] $\partial h(0)$ is nonempty in $Y^*$;
- dual stability: there exists $u \in V$ whose canonical image $J_V(u) \in V^{**}$ lies in the [[Subdifferential]] $\partial k(0)$.

Then:
- primal and dual normality together with primal and dual solvability are equivalent to primal and dual stability; and
- primal and dual stability are equivalent to primal stability together with primal solvability.

## Why it matters

This equivalence unifies normality, stability, and primal-dual attainment in Ekeland–Témam perturbation duality and underpins the saddle-point characterization under stability in [[Lagrangian-Primal-Optimal-Iff-Saddle-Point]].

## Proof idea

Any subgradient $\bar{p}^* \in \partial h(0)$ certifies finite common optimal value $h(0) = -k(0)$, dual solvability at $\bar{p}^*$, and lower semicontinuity of $h$ at $0$ and of $k$ at $0$ in the weak-$*$ topology. By Fenchel–Moreau biconjugation on $\Phi \in \Gamma_0(V \times Y)$, $J_V(\bar{u}) \in \partial k(0)$ is equivalent to $k(0) \in \mathbb{R}$ and $\Phi(\bar{u}, 0) = -k(0)$, yielding the equivalence between dual stability and primal solvability whenever primal stability holds. Finally, primal normality and dual solvability imply primal stability via Hahn–Banach separation on the closed epigraph of $h$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §2, Corollary III.2.1, printed p. 52.

In Ekeland–Témam, $(V, V^*)$ is placed in separating duality so the continuous dual of $V^*$ is $V$ itself. On a general (possibly non-reflexive) normed space $V$, dual stability is faithfully stated as `∃ u : V, NormedSpace.inclusionInDoubleDual ℝ V u ∈ subdifferential k 0` (on $V = c_0$, replacing this by `(subdifferential k 0).Nonempty` in $V^{**} = \ell^\infty$ makes `(ii) ↔ (iii)` false); dual normality uses weak-$*$ lower semicontinuity via `WeakDual ℝ V`.

Vacuity check: both normality and stability explicitly require finiteness (`≠ ⊥` and `≠ ⊤`) of $h(0)$ and $k(0)$, so the solvability equations cannot hold vacuously at $\pm\infty$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.Lagrangian`

**Lean:** `AnalysisBase.Convex.normal_solvable_iff_stable`, in `AnalysisBase.Convex.Lagrangian`

```lean
AnalysisBase.Convex.normal_solvable_iff_stable.{u_1, u_2} {V : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (Φ : V × Y → EReal) (hΦ : AnalysisBase.Convex.IsProper Φ)
  (hΦc : ConvexOn ℝ {z | Φ z < ⊤} fun z => (Φ z).toReal) (hΦl : LowerSemicontinuous Φ) :
  have h := fun p => ⨅ u, Φ (u, p);
  have k := fun ustar =>
    ⨅ pstar, AnalysisBase.Convex.conjugate Φ (ContinuousLinearMap.coprod ustar pstar);
  have P_normal := h 0 ≠ ⊥ ∧ h 0 ≠ ⊤ ∧ LowerSemicontinuousAt h 0;
  have Pstar_normal :=
    k 0 ≠ ⊥ ∧ k 0 ≠ ⊤ ∧ LowerSemicontinuousAt (fun w => k (WeakDual.toStrongDual w)) 0;
  have P_solvable := ∃ ubar, Φ (ubar, 0) = h 0;
  have Pstar_solvable :=
    ∃ pstarbar, -AnalysisBase.Convex.conjugate Φ (ContinuousLinearMap.coprod 0 pstarbar) = -k 0;
  have P_stable := (AnalysisBase.Convex.subdifferential h 0).Nonempty;
  have Pstar_stable :=
    ∃ u, (NormedSpace.inclusionInDoubleDual ℝ V) u ∈ AnalysisBase.Convex.subdifferential k 0;
  (P_normal ∧ Pstar_normal ∧ P_solvable ∧ Pstar_solvable ↔ P_stable ∧ Pstar_stable) ∧
    (P_stable ∧ Pstar_stable ↔ P_stable ∧ P_solvable)
```

**Proof record:** [[Duality-Normal-Solvable-Iff-Stable.proof]]

## Lean dependencies

- [[Fenchel-Conjugate]]
- [[Proper-Function]]
- [[Subdifferential]]
<!-- generated:end -->

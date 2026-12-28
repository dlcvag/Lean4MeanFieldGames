---
type: "theorem"
title: "Cone-constraint perturbation function is proper, closed, and convex"
summary: "The perturbation function of a convex program with closed cone constraints is proper, lower semicontinuous, and convex on its effective domain."
tags: ["analysis", "convex-analysis", "duality", "cone-constraints"]
aliases: []
lean: ["AnalysisBase.Convex.conePerturbation_proper_lsc_convexOn"]
challenge: "Challenges.AnalysisBase.Convex.ConeConstraints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, let $A \subseteq V$ be nonempty, closed, and convex, and let $K \subseteq Y$ be a closed pointed convex cone with dual cone $K^*$.
Let $J : V \to \mathbb{R}$ be convex and lower semicontinuous on $A$, and let $B : V \to Y$ be $K$-convex on $A$ and scalarwise lower semicontinuous on $A$ against $K^*$.
Define $\Phi : V \times Y \to \overline{\mathbb{R}}$ by
$$
\Phi(u, p) := \begin{cases} J(u) & \text{if } u \in A \text{ and } p - B(u) \in K, \\ +\infty & \text{otherwise.} \end{cases}
$$
Then $\Phi$ is a [[Proper-Function]], is lower semicontinuous on $V \times Y$, and its real part $(u, p) \mapsto \operatorname{toReal}(\Phi(u, p))$ is convex on the effective domain $\{ w \in V \times Y : \Phi(w) < +\infty \}$.

## Why it matters

Placing the perturbation function $\Phi$ in $\Gamma_0(V \times Y)$ unlocks the general Fenchel–Rockafellar perturbation duality framework of Ekeland–Témam Chapter III for convex programs with cone inequality constraints.

## Proof idea

By [[Cone-Constraint-Sets-Closed-Convex]], the joint constraint set $C = \{ (u, p) : u \in A,\, p - B(u) \in K \}$ is closed and convex. Picking any $u_0 \in A$ gives $(u_0, B(u_0)) \in C$ with $\Phi(u_0, B(u_0)) = J(u_0) < +\infty$, while $\Phi$ never takes $-\infty$, so $\Phi$ is proper. For every $r \in \mathbb{R}$, the sublevel set $\{ \Phi \le r \} = C \cap (\{ u \in A : J(u) \le r \} \times Y)$ is closed, giving lower semicontinuity; convexity on $C$ follows from convexity of $C$ and $J$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §5, Lemma III.5.2, printed p. 65 (eqs. (5.17), (5.22)).

Lean weakens the book's primal feasibility condition (5.13) ($\{ u \in A : B(u) \le 0 \} \ne \emptyset$) to `A.Nonempty`, because any $u_0 \in A$ already yields $(u_0, B(u_0)) \in C$ with finite value $J(u_0)$. As in Lemma III.5.1, $V$ and $Y$ are arbitrary real normed spaces rather than reflexive Banach spaces. Membership in $\Gamma_0(V \times Y)$ is represented as `IsProper Φ ∧ LowerSemicontinuous Φ ∧ ConvexOn ℝ {w | Φ w < ⊤} (fun w => (Φ w).toReal)`.

Vacuity check: on the effective domain $\{ w \mid \Phi w < \top \}$, $\Phi(w) = (J w.1 : \mathrm{EReal})$ is finite, so `EReal.toReal` is never applied to $\pm\infty$. Hypotheses are satisfiable and standard.

**Scope: the normed case of the source.** Ekeland and Témam state Lemma III.5.2 for pairs of real locally convex spaces in duality, $(V,V^*)$ and $(Y,Y^*)$ (the standing setting of printed p. 63). This note proves only the case in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their continuous duals. It does not cover the locally convex spaces that are not normable, for example $\mathbb{R}^{\mathbb{N}}$ with the product topology, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConeConstraints`

**Lean:** `AnalysisBase.Convex.conePerturbation_proper_lsc_convexOn`, in `AnalysisBase.Convex.ConeConstraints`

```lean
AnalysisBase.Convex.conePerturbation_proper_lsc_convexOn.{u_1, u_2} {V : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Set V}
  (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A) (K : PointedCone ℝ Y)
  (hK_closed : IsClosed ↑K) (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J)
  (hJ_lsc : LowerSemicontinuousOn J A) (B : V → Y)
  (hB_conv :
    ∀ u ∈ A,
      ∀ v ∈ A, ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → a • B u + b • B v - B (a • u + b • v) ∈ K)
  (hB_lsc :
    ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip ↑K,
      LowerSemicontinuousOn (fun u => q (B u)) A) :
  have Φ := fun w => if w.1 ∈ A ∧ w.2 - B w.1 ∈ K then ↑(J w.1) else ⊤;
  AnalysisBase.Convex.IsProper Φ ∧
    LowerSemicontinuous Φ ∧ ConvexOn ℝ {w | Φ w < ⊤} fun w => (Φ w).toReal
```

**Proof record:** [[Cone-Perturbation-Proper-Closed-Convex.proof]]

## Lean dependencies

- [[Proper-Function]]
<!-- generated:end -->

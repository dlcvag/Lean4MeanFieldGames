---
type: "theorem"
title: "Slater's condition implies stability of cone-constrained programs"
summary: "Under Slater's interior qualification condition and a primal infimum above minus infinity, the cone-constraint perturbation value function is proper, convex, and subdifferentiable at zero."
tags: ["analysis", "convex-analysis", "duality", "cone-constraints"]
aliases: []
lean: ["AnalysisBase.Convex.coneValueFunction_proper_convex_supported_of_slater"]
challenge: "Challenges.AnalysisBase.Convex.ConeConstraints"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ and $Y$ be real normed spaces, let $A \subseteq V$ be convex, let $K \subseteq Y$ be a pointed convex cone, let $J : V \to \mathbb{R}$ be convex on $A$, and let $B : V \to Y$ be $K$-convex on $A$.
Assume Slater's condition: there exists $u_0 \in A$ such that $-B(u_0) \in \operatorname{int} K$; and assume that the primal infimum satisfies
$$
-\infty < \inf_{\substack{u \in A \\ -B(u) \in K}} J(u)
$$
in $\overline{\mathbb{R}}$.
Define the perturbation value function $h : Y \to \overline{\mathbb{R}}$ by
$$
h(p) := \inf_{\substack{u \in A \\ p - B(u) \in K}} J(u).
$$
Then $h$ is a [[Proper-Function]], its real part $p \mapsto \operatorname{toReal}(h(p))$ is convex on $\{ p \in Y : h(p) < +\infty \}$, and the [[Subdifferential]] $\partial h(0)$ is nonempty.

## Why it matters

Nonemptiness of $\partial h(0)$ is precisely stability of the cone-constrained convex program in the sense of Ekeland–Témam Definition III.2.2, which yields zero duality gap, dual attainment in [[Cone-Strong-Duality-Coercive]], and the multipliers in [[Kuhn-Tucker-Convex-Constraints]].

## Proof idea

By continuity of $p \mapsto p - B(u_0)$ at $0$, Slater's point $u_0$ remains feasible on a ball $B(0, r) \subseteq Y$, bounding $h \le J(u_0)$ on $B(0, r)$. Convexity of the epigraph of $h$ together with $h(0) > -\infty$ implies $h(p) > -\infty$ everywhere, so $h$ is proper and convex on its effective domain. Applying geometric Hahn–Banach separation to the open interior of the epigraph of $h$ and the boundary point $(0, h(0))$ produces a continuous supporting functional in $\partial h(0)$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter III, §5, Proposition III.5.1, printed p. 66 (eq. (5.24)), together with Definition III.2.2 (p. 51) and Proposition III.2.3 (p. 52).

Closedness of $A$ and $K$ and lower semicontinuity of $J$ and $B$ are not needed for stability and are omitted, allowing direct application to [[Kuhn-Tucker-Convex-Constraints]]. Only $-\infty < h(0)$ is assumed since Slater's point $u_0$ automatically ensures $h(0) \le J(u_0) < +\infty$. Stability is encoded directly by `(subdifferential h 0).Nonempty`, which includes finiteness of $h(0)$ by definition of [[Subdifferential]].

Vacuity check: the infima are taken in `EReal` (so infeasible perturbations correctly yield $+\infty$ and unbounded-below problems yield $-\infty$ rather than defaulting to `0 : ℝ`); on $\{ p \mid h p < \top \}$, properness guarantees $h(p) \in \mathbb{R}$, so `EReal.toReal` is never applied to $\pm\infty$.

**Scope: the normed case of the source.** Ekeland and Témam state Proposition III.5.1 for pairs of real locally convex spaces in duality, $(V,V^*)$ and $(Y,Y^*)$ (the standing setting of printed p. 63). This note proves only the case in which $V$ and $Y$ are real normed spaces and $V^*$, $Y^*$ are their continuous duals. It does not cover the locally convex spaces that are not normable, for example $\mathbb{R}^{\mathbb{N}}$ with the product topology, so it is a restricted case in the sense of section 7 of `plan.md` and does not count as the source's full result.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.ConeConstraints`

**Lean:** `AnalysisBase.Convex.coneValueFunction_proper_convex_supported_of_slater`, in `AnalysisBase.Convex.ConeConstraints`

```lean
AnalysisBase.Convex.coneValueFunction_proper_convex_supported_of_slater.{u_1, u_2} {V : Type u_1}
  {Y : Type u_2} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : Set V} (hA_conv : Convex ℝ A) (K : PointedCone ℝ Y) (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J)
  (B : V → Y)
  (hB_conv :
    ∀ u ∈ A,
      ∀ v ∈ A, ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 → a • B u + b • B v - B (a • u + b • v) ∈ K)
  (hslater : ∃ u₀ ∈ A, -B u₀ ∈ interior ↑K) (hfin : ⊥ < ⨅ u ∈ {u | u ∈ A ∧ -B u ∈ K}, ↑(J u)) :
  have h := fun p => ⨅ u ∈ {u | u ∈ A ∧ p - B u ∈ K}, ↑(J u);
  AnalysisBase.Convex.IsProper h ∧
    (ConvexOn ℝ {p | h p < ⊤} fun p => (h p).toReal) ∧
      (AnalysisBase.Convex.subdifferential h 0).Nonempty
```

**Proof record:** [[Cone-Slater-Stability.proof]]

## Lean dependencies

- [[Proper-Function]]
- [[Subdifferential]]
<!-- generated:end -->

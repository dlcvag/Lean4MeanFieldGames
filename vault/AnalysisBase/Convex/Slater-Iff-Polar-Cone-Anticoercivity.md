---
type: "theorem"
title: "Equivalence of Slater's condition and polar-cone anti-coercivity"
summary: "For a nonempty closed convex cone, Slater's interior condition -B(u₀) ∈ int C is equivalent to p*(B(u₀)) → -∞ as ‖p*‖ → ∞ along the dual cone C*."
tags: ["analysis", "convex-analysis", "duality", "cone-constraints"]
aliases: []
lean: ["AnalysisBase.Convex.slater_iff_polar_anticoercive"]
challenge: "Challenges.AnalysisBase.Convex.PerturbationLagrangian"
sources: ["Ekeland"]
authored_by: ["antigravity"]
---

## Statement

Let $V$ be a type, let $Y$ be a real normed space, let $C \subseteq Y$ be a nonempty closed convex cone ($t y \in C$ for all $y \in C$ and $t \ge 0$), let $B : V \to Y$, and let $u_0 \in V$.
Let $C^* := \{ p^* \in Y^* : \forall y \in C,\, 0 \le p^*(y) \}$ be the dual cone of $C$.
Then $-B(u_0) \in \operatorname{int} C$ if and only if
$$
p^*(B(u_0)) \longrightarrow -\infty \qquad \text{as } \lVert p^* \rVert \to +\infty \text{ with } p^* \in C^*.
$$

## Why it matters

This lemma bridges Slater's geometric interior qualification condition in cone-constrained optimization with the dual coercivity hypothesis in minimax theory, explaining why [[Cone-Constrained-Lagrangian-Strong-Duality]] and [[Saddle-Point-Coercive-Reflexive]] are dual manifestations of the same condition.

## Proof idea

If $\overline{B}(-B(u_0), r) \subseteq C$ with $r > 0$, then for every $p^* \in C^*$ and $\lVert w \rVert \le r/2$ we have $p^*(-B(u_0) - w) \ge 0$, so $p^*(B(u_0)) \le -(r/2) \lVert p^* \rVert \to -\infty$ as $\lVert p^* \rVert \to \infty$. Conversely, if $-B(u_0) \notin \operatorname{int} C$, then every ball around $-B(u_0)$ contains a point outside the closed convex cone $C$; separating that point from $C$ via Hahn–Banach produces unit functionals $q_n \in C^*$ with $q_n(B(u_0)) \to 0$ (or $\ge -\varepsilon$), whose positive scalings $t q_n \in C^*$ violate $p^*(B(u_0)) \to -\infty$.

## Fidelity

Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems*, SIAM (1999), Chapter VI, §4.2, Lemma VI.4.4, printed pp. 184–185 (eqs. (4.21)–(4.26) and Footnote (1)).

Anti-coercivity along $C^*$ as $\lVert p^* \rVert \to +\infty$ is stated via `Filter.Tendsto` along `comap norm atTop ⊓ 𝓟 CStar` to `atBot`. In the degenerate case $C = Y$ (where $C^* = \{0\}$), both sides hold (`-B u₀ ∈ interior univ = univ` and the filter is `⊥`); for every proper cone $C \subsetneq Y$, $C^*$ contains a nonzero ray and the filter is nontrivial.

Vacuity check: holds on arbitrary real normed spaces $Y$ without reflexivity or completeness; no partial functions or default values appear. No project-specific definition enters the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.PerturbationLagrangian`

**Lean:** `AnalysisBase.Convex.slater_iff_polar_anticoercive`, in `AnalysisBase.Convex.PerturbationLagrangian`

```lean
AnalysisBase.Convex.slater_iff_polar_anticoercive.{u_1, u_2} {V : Type u_1} {Y : Type u_2}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : Set Y} (B : V → Y) (u₀ : V) (hC_ne : C.Nonempty)
  (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
  (hC_cone : ∀ y ∈ C, ∀ (t : ℝ), 0 ≤ t → t • y ∈ C) :
  -B u₀ ∈ interior C ↔
    Filter.Tendsto (fun pStar => pStar (B u₀))
      (Filter.comap norm Filter.atTop ⊓ Filter.principal {pStar | ∀ y ∈ C, 0 ≤ pStar y})
      Filter.atBot
```

**Proof record:** [[Slater-Iff-Polar-Cone-Anticoercivity.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

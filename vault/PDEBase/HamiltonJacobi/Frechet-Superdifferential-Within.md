---
type: "definition"
title: "Fréchet superdifferential relative to a set"
summary: "The set D⁺_Ω u(x) of p such that, for every ε > 0, u(y) ≤ u(x) + ⟨p, y − x⟩ + ε|y − x| for all y in Ω close enough to x."
tags: ["analysis", "hamilton-jacobi", "viscosity-solutions"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.frechetSuperdiffWithin"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $E$ be a real inner product space, $\Omega \subseteq E$, $u : E \to \mathbb{R}$ and $x \in E$. The **Fréchet superdifferential of $u$ at $x$ relative to $\Omega$** is
$$
D^+_\Omega u(x) = \bigl\{ p \in E : \text{for every } \varepsilon > 0,\ u(y) \le u(x) + \langle p, y - x \rangle + \varepsilon \lVert y - x \rVert \text{ for all } y \in \Omega \text{ close enough to } x \bigr\}.
$$
"For all $y \in \Omega$ close enough to $x$" means: for all $y \in \Omega \cap B(x, \delta)$, for some $\delta > 0$ depending on $\varepsilon$. When $\Omega$ is a neighbourhood of $x$, in particular when $\Omega$ is open and $x \in \Omega$, it is the [[Frechet-Superdifferential]] $D^+u(x)$. Its mirror is [[Frechet-Subdifferential-Within]].

## Why it matters

It is the set over which [[Static-Viscosity-Subsolution]] asks its test inequality. Taking it relative to $\Omega$ makes the viscosity predicates depend only on the values of $u$ on $\Omega$, as the owner's ruling R13 of 4 December 2026 requires.

## Behaviour

It always contains the ambient superdifferential $D^+u(x)$ (`frechetSuperdiff_subset_frechetSuperdiffWithin`), with equality when $\Omega$ is a neighbourhood of $x$ (`frechetSuperdiffWithin_eq_of_mem_nhds`) and in particular for $\Omega = E$ (`frechetSuperdiffWithin_univ`). It satisfies $p \in D^+_\Omega(-u)(x) \iff -p \in D^-_\Omega u(x)$ (`mem_frechetSuperdiffWithin_neg_iff`). These are in `PDEBase.HamiltonJacobi.StaticViscosity`.

Examples on $E = \mathbb{R}$. For $u(y) = -\lvert y \rvert$ and $\Omega = \mathbb{R}$, $D^+_\Omega u(0) = [-1, 1]$. For $u(y) = \lvert y \rvert$ and $\Omega = \mathbb{R}$, $D^+_\Omega u(0) = \emptyset$, but for $\Omega = [0, \infty)$ it is $[1, \infty)$: only $y \ge 0$ is tested, a one-sided condition. If $x$ is an isolated point of $\Omega$, or $x \notin \overline{\Omega}$, every $p$ belongs to $D^+_\Omega u(x)$, since the condition holds for $y = x$ and there is no other $y$ nearby.

## Fidelity

Tran (2021), Definition 1.7, `chapter1-HJ.tex`, lines 392–399. Tran defines $D^+u(x)$ for $u$ on an open $\Omega \subseteq \mathbb{R}^n$ by $\limsup_{y \to x} \frac{u(y) - u(x) - p \cdot (y - x)}{\lvert y - x \rvert} \le 0$. Differences:

- The $\varepsilon$-form replaces the upper limit; on open sets the two agree, as for the ambient differential ([[Frechet-Differentials-Limsup-Characterization]]). The point $y = x$ is allowed, where the inequality holds trivially, so it changes nothing.
- **Extension beyond Tran, disclosed.** Tran takes $\Omega$ open, where $D^+_\Omega u(x) = D^+u(x)$ for $x \in \Omega$. The relative version for an arbitrary set is ours, introduced by ruling R13 (`pending_decisions.md`, `docs/SPEC_CHANGES.md`), and at a point of $\Omega$ on its boundary it is a one-sided condition that Tran does not define.
- The space is a general real inner product space, not only $\mathbb{R}^n$; the viscosity predicates use it with $E = \mathbb{R}^n$ as `EuclideanSpace ℝ (Fin n)`.

Vacuity check: the set is a set-builder over an $\varepsilon$-predicate with no derivative, integral, infimum, supremum or division, so no junk value arises. The examples show it can be empty, a proper subset, or everything. That it is everything at isolated points and away from $\overline{\Omega}$ is intended and stated above.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.frechetSuperdiffWithin`, in `PDEBase.Spec.HamiltonJacobi.StaticViscosity`

```lean
PDEBase.HamiltonJacobi.frechetSuperdiffWithin.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (Ω : Set E) (u : E → ℝ) (x : E) : Set E
```

## Lean dependencies

None with notes.
<!-- generated:end -->
